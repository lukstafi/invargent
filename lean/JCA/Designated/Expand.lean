import JCA.Designated.Frontier

namespace JCA.Designated.Frontier
open Pattern Certificate Classical

variable {S : Type} {rank : S → Nat} {n : Nat}
    {M : List (Term rank n)} {p u : Term rank n}

theorem Stop.scope (s : Stop M p u) {x} (h : occurs x u) : occurs x p := by
  induction s with
  | here => exact h
  | next _ i _ ih => exact ⟨i,ih h⟩

theorem Below.scope (s : Below M p u) {x} (h : occurs x u) : occurs x p := by
  cases s with
  | child i tail => exact ⟨i,tail.scope h⟩

variable (z : Zero rank) (A : Term rank n → Prop)
    (get : ∀ v, A v → Term rank n)

noncomputable def expand : Term rank n → Term rank n
  | .hole x => if h : A (hole x) then get _ h else z.term
  | .node g args => if h : A (node g args) then get _ h else node g (fun j => expand (args j))

theorem expand_hit (h : A p) : expand z A get p = get p h := by
  cases p <;> rw [expand,dif_pos h]

theorem expand_made (p : Term rank n) :
    Made (fun t => ∃ a, ∃ h : A a, get a h = t) (expand z A get p) := by
  induction p with
  | hole i =>
    rw [expand]
    split
    · exact .leaf ⟨_,by assumption,rfl⟩
    · exact .node fun i => (Generators.no_child (n := n) z rfl i).elim
  | node g args ih =>
    rw [expand]
    split
    · exact .leaf ⟨_,by assumption,rfl⟩
    · exact .node ih

theorem expand_eval (ν : Bodies rank n) (h : ∀ v (m : A v), (get v m).sub ν = v)
    (made : Made A p) : (expand z A get p).sub ν = p := by
  induction made with
  | leaf yes => rw [expand_hit z A get yes,h]
  | @node g args _ ih =>
    rw [expand]
    split
    · exact h _ _
    · simp only [sub,ih]

/-- One decoder table suffices for the entire value at a given mark.
    Generator leaves point to other marks in the first-stage table. -/
theorem expand_closed {G ts : List (Term rank n)}
    (closed : Certificate.Closed ts)
    (mapped : ∀ p ∈ ts, expand z A get p ∈ G)
    (refs : ∀ p (h : A p), get p h ∈ G) {g : S} {args : Fin (rank g) → Term rank n}
    (m : node g args ∈ ts.map (expand z A get))
    (i : Fin (rank g)) :
    args i ∈ G ∨ node g args ∈ G ∧ ∃ p, ∃ h : A p, get p h = node g args := by
  obtain ⟨p,h,e⟩ := List.mem_map.mp m
  by_cases yes : A p
  · rw [expand_hit z A get yes] at e
    exact .inr ⟨e ▸ refs _ yes,p,yes,e⟩
  cases p with
  | hole x =>
    rw [expand,dif_neg yes] at e
    exact (Generators.no_child z e.symm i).elim
  | node f xs =>
    rw [expand,dif_neg yes] at e
    cases e
    exact .inl (mapped _ (closed h i))

end JCA.Designated.Frontier
