import InvarGenT.Linear.Encode

namespace InvarGenT.Linear
open Indexed Symbolic Symbolic.SortModel

/-- A bound still applies after reassigning coordinates if it reads
    none of them. -/
def restrict (xs : List Name) (rs : Rows) :=
  rs.filter fun r => r.terms.all fun t => !xs.contains t.1

theorem restrict_holds {ρ : Val} {rs : Rows} (ok : Satisfies ρ rs) (xs : List Name) (τ : Val) :
    Satisfies (write (L := integers.language) xs ρ τ) (restrict xs rs) := by
  let σ : Val := write (L := integers.language) xs ρ τ
  have same (ts : List (Name × Int)) (all : ts.all fun t => !xs.contains t.1) :
      Row.dot σ ts = Row.dot ρ ts := by
    induction ts with
    | nil => rfl
    | cons p ts ih =>
      obtain ⟨x,c⟩ := p
      obtain ⟨hx,ht⟩ := Bool.and_eq_true _ _ |>.mp all
      have e : σ x = ρ x := write_out (L := integers.language) ρ τ
        (by simpa using hx)
      rw [Row.dot,Row.dot,e,ih ht]
  intro r hr
  obtain ⟨m,h⟩ := List.mem_filter.mp hr
  change r.Holds σ
  rw [Row.Holds,Row.eval,same _ h]
  exact ok _ m

/-- A residual existential may use the current valuation as witness.
    This can establish a universal body or succeed under a premise
    fixing the coordinates to particular values. -/
def prove (rs : Rows) : Indexed.F → Bool
  | .top => true
  | .atom a => proveAtom rs a
  | .and p q => prove rs p && prove rs q
  | .imp ps q => prove (collect ps ++ rs) q
  | .all xs p => prove (restrict xs rs) p
  | .ex _ p | .satEx _ p => prove rs p

theorem prove_sound {ρ : Val} {rs : Rows} {p : Indexed.F}
    (yes : prove rs p) (ok : Satisfies ρ rs) : Indexed.valid ρ p := by
  induction p generalizing ρ rs with
  | top => trivial
  | atom a => exact proveAtom_sound yes ok
  | and p q ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp yes
    exact ⟨ih l ok,jh r ok⟩
  | imp ps q ih =>
    intro pre
    exact ih yes ((append_sat ..).mpr ⟨collect_holds pre,ok⟩)
  | all xs p ih => exact fun τ => ih yes (restrict_holds ok xs τ)
  | ex xs p ih =>
    simp only [Indexed.valid,Form.holds_ex]
    exact ⟨ρ,by rw [write_id]; exact ih yes ok⟩
  | satEx xs p ih =>
    simp only [Indexed.valid,Form.holds_satEx]
    exact ⟨(),ρ,by rw [write_id]; exact ih yes ok⟩

def test (ρ : Val) : Atom → Bool
  | .eq l r => val ρ l == val ρ r
  | .le l r => decide (val ρ l ≤ val ρ r)

theorem test_iff (ρ : Val) (a : Atom) : test ρ a ↔ holds ρ a := by
  cases a with
  | eq => exact beq_iff_eq
  | le => exact decide_eq_true_iff

def model (ρ : Val) : Indexed.F → Bool
  | .top => true
  | .atom a => test ρ a
  | .and p q => model ρ p && model ρ q
  | .imp ps q => !(ps.all (test ρ)) || model ρ q
  | .all xs p => prove [] (.all xs p)
  | .ex _ p | .satEx _ p => model ρ p

theorem model_sound {ρ : Val} {p : Indexed.F} (h : model ρ p) : Indexed.valid ρ p := by
  induction p with
  | top => trivial
  | atom a => exact (test_iff _ _).mp h
  | and p q ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true _ _ |>.mp h
    exact ⟨ih a,jh b⟩
  | imp ps q ih =>
    intro pre
    have all : ps.all (test ρ) := List.all_eq_true.mpr fun a m =>
      (test_iff ρ a).mpr (pre a m)
    exact ih (by simpa [model,all] using h)
  | all xs p => exact prove_sound h (by simp [Satisfies])
  | ex xs p ih =>
    simp only [Indexed.valid,Form.holds_ex]
    exact ⟨ρ,by rw [write_id]; exact ih h⟩
  | satEx xs p ih =>
    simp only [Indexed.valid,Form.holds_satEx]
    exact ⟨(),ρ,by rw [write_id]; exact ih h⟩

end InvarGenT.Linear
