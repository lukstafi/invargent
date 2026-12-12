import JCA.RationalSearch.Graphs

/- A second checker avoids enumerating ground models. A finite table
   merges classes until all current demands have equal endpoints. -/
namespace JCA.RationalSearch.Merge
variable {n : Nat} {T : Type}

abbrev Table (n : Nat) := Fin n → Fin n
abbrev Edge (n : Nat) := Fin n × Fin n

def join (t : Table n) (p : Edge n) : Table n :=
  let a := t p.1
  let b := t p.2
  fun i => let u := t i; if u = a then b else u

def Rooted (t : Table n) := ∀ i, t (t i) = t i

def roots (t : Table n) := (range n).items.filter fun i => decide (t i = i)

theorem joined {t : Table n} (rt : Rooted t) {p : Edge n} (ne : t p.1 ≠ t p.2) :
    Rooted (join t p) := by
  intro i
  simp only [join]
  split
  · rw [rt,if_neg (Ne.symm ne)]
  · rename_i diff
    rw [rt,if_neg diff]

theorem decrease {t : Table n} (rt : Rooted t) {p : Edge n} (ne : t p.1 ≠ t p.2) :
    (roots (join t p)).length < (roots t).length := by
  let r := fun i => decide (join t p i = i)
  have eq : roots (join t p) = (roots t).filter r := by
    unfold roots
    rw [List.filter_filter]
    apply List.filter_congr
    intro i _
    simp only [r]
    by_cases h : join t p i = i
    · have k : t i = i := by
        simp only [join] at h
        split at h
        · subst i; exact rt _
        · exact h
      simp [k]
    · simp [h]
  rw [eq]
  apply List.length_filter_lt_length_iff_exists.mpr
  refine ⟨t p.1, List.mem_filter.mpr ⟨(range _).complete _,decide_eq_true (rt _)⟩,?_⟩
  simp [r,join,rt _,Ne.symm ne]

def Respects (z : Fin n → T) (t : Table n) := ∀ i, z (t i) = z i

theorem keep {z : Fin n → T} {t : Table n} (ok : Respects z t)
    {p : Edge n} (h : z p.1 = z p.2) : Respects z (join t p) := by
  intro i
  simp only [join]
  split
  · rename_i eq
    exact (ok _).trans (h.symm.trans ((ok _).symm.trans
      ((congrArg z eq.symm).trans (ok _))))
  · exact ok _

def materialize (t : Table n) : Table n :=
  fun i => (Vector.ofFn t)[i.val]

theorem materialize_eq (t : Table n) : materialize t = t :=
  funext fun i => Vector.getElem_ofFn i.isLt

variable (req : Table n → List (Edge n))

def close : Nat → Table n → Table n
  | 0, t => t
  | k+1, t =>
    match (req t).find? (fun p => decide (t p.1 ≠ t p.2)) with
    | none => t
    | some p =>
      let next := Vector.ofFn (join t p)
      close k (fun i => next[i.val])

theorem stable (k : Nat) (t : Table n) (rt : Rooted t) (h : (roots t).length < k) :
    ∀ p ∈ req (close req k t), close req k t p.1 = close req k t p.2 := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [close]
    cases e : (req t).find? _ with
    | none =>
      intro p m
      exact Classical.byContradiction (fun ne => List.find?_eq_none.mp e p m (decide_eq_true ne))
    | some p =>
      have test := List.find?_some e
      have ne : t p.1 ≠ t p.2 := of_decide_eq_true test
      have lt := decrease rt ne
      change ∀ q ∈ req (close req k (materialize (join t p))),
        close req k (materialize (join t p)) q.1 = close req k (materialize (join t p)) q.2
      rw [materialize_eq]
      exact ih _ (joined rt ne) (by omega)

theorem preserve {z : Fin n → T} (law : ∀ t, Respects z t → ∀ p ∈ req t, z p.1 = z p.2)
    (k : Nat) {t : Table n} (h : Respects z t) : Respects z (close req k t) := by
  induction k generalizing t with
  | zero => exact h
  | succ k ih =>
    rw [close]
    split
    · exact h
    · rename_i p e
      change Respects z (close req k (materialize (join t p)))
      rw [materialize_eq]
      exact ih (keep h (law _ h _ (List.mem_of_find?_eq_some e)))

def solve := close req (n+1) id

theorem solved : ∀ p ∈ req (solve req), solve req p.1 = solve req p.2 := by
  apply stable req _ id (fun _ => rfl)
  have le := List.length_filter_le (fun i => decide (id i = i)) (range n).items
  simp only [range,List.length_ofFn] at le
  exact Nat.lt_succ_of_le le

end JCA.RationalSearch.Merge
