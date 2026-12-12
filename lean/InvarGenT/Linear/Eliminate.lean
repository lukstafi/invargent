import InvarGenT.Linear.Rows

namespace InvarGenT.Linear
open Indexed

/-- The bound is a constant false inequality. -/
def Row.absurd (r : Row) := r.terms.isEmpty && decide (r.constant < 0)

theorem Row.absurd_false {ρ : Val} {r : Row} (h : r.absurd) : ¬r.Holds ρ := by
  simp only [absurd,Bool.and_eq_true,List.isEmpty_iff,decide_eq_true_eq] at h
  simp [Holds,eval,h.1,dot]; omega

def Row.coeff (x : Name) (r : Row) := (r.terms.lookup x).getD 0

/-- A nonnegative combination of two bounds. The sign tests are
    useful for cancellation, but only nonnegativity matters for soundness. -/
def resolve (x : Name) (p q : Row) : Row :=
  (p.scale (-q.coeff x)).add (q.scale (p.coeff x))

/-- Fourier–Motzkin projection, discarding the one-sided bounds.
    We use only its necessary conditions over integers. -/
def project (x : Name) (rs : Rows) : Rows :=
  let free := rs.filter (fun r => r.coeff x == 0)
  let pos := rs.filter (fun r => 0 < r.coeff x)
  let neg := rs.filter (fun r => r.coeff x < 0)
  free ++ pos.flatMap (fun p => neg.map (fun q => resolve x p q))

theorem project_holds {rs : Rows} {ρ : Val} (ok : Satisfies ρ rs) (x : Name) :
    Satisfies ρ (project x rs) := by
  intro r m
  rcases List.mem_append.mp m with h | h
  · exact ok _ (List.mem_filter.mp h).1
  · obtain ⟨p,mp,m⟩ := List.mem_flatMap.mp h
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    obtain ⟨hp,pos⟩ := List.mem_filter.mp mp
    obtain ⟨hq,neg⟩ := List.mem_filter.mp mq
    have a := of_decide_eq_true pos
    have b := of_decide_eq_true neg
    exact Row.add_holds ρ (Row.scale_holds ρ (by omega) (ok _ hp))
      (Row.scale_holds ρ (by omega) (ok _ hq))

/-- Stop with no proof when a projection would require too many rows
    or when the variable budget is exhausted. -/
def refute (maxRows : Nat) : Nat → Rows → Bool
  | 0, rs => rs.any Row.absurd
  | n+1, rs =>
    if rs.any Row.absurd then true
    else
      let live := rs.filter (fun r => !r.terms.isEmpty)
      if live.length > maxRows then false
      else match live with
        | ⟨_,(x,_)::_⟩ :: _ => refute maxRows n (project x live)
        | _ => false

theorem refute_sound {ρ : Val} {rs : Rows} {fuel cap : Nat}
    (proof : refute cap fuel rs) : ¬Satisfies ρ rs := by
  intro ok
  induction fuel generalizing rs with
  | zero =>
    obtain ⟨r,m,h⟩ := List.any_eq_true.mp proof
    exact Row.absurd_false h (ok _ m)
  | succ n ih =>
    rw [refute] at proof
    split at proof
    · rename_i h
      obtain ⟨r,m,hr⟩ := List.any_eq_true.mp h
      exact Row.absurd_false hr (ok _ m)
    · dsimp only at proof
      split at proof
      · contradiction
      split at proof
      · apply ih proof
        apply project_holds
        exact fun _ h => ok _ (List.mem_filter.mp h).1
      · contradiction

def proveRow (rs : Rows) (r : Row) := refute 64 32 (r.negate :: rs)

theorem proveRow_sound {ρ : Val} {rs : Rows} {r : Row}
    (proof : proveRow rs r) (ok : Satisfies ρ rs) : r.Holds ρ := by
  apply Classical.byContradiction
  intro no
  exact refute_sound proof ((cons_sat ρ ..).mpr ⟨(r.holds_negate ρ).mpr no,ok⟩)

end InvarGenT.Linear
