import JCA.RationalMGU.Base

/- Subterms of the finite equations, together with any requested
   coordinates that need not occur in the equations themselves. -/
namespace JCA.Rational.Closure
variable {S V : Type} {rank : S → Nat} (E : Constraint rank V) (xs : List V)

def terms : Pattern rank V → List (Pattern rank V)
  | .hole x => [.hole x]
  | .node g args => .node g args :: (List.ofFn fun i => terms (args i)).flatten

theorem self (p : Pattern rank V) : p ∈ terms p := by
  cases p <;> exact .head _

theorem children {g : S} {args : Fin (rank g) → Pattern rank V}
    (p : Pattern rank V) (h : .node g args ∈ terms p) (i : Fin (rank g)) :
    args i ∈ terms p := by
  induction p with
  | hole x => simp [terms] at h
  | node f bs ih =>
    rw [terms] at h ⊢
    rcases List.mem_cons.mp h with eq | tail
    · cases eq
      exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,self _⟩)
    · obtain ⟨_,m,hj⟩ := List.mem_flatten.mp tail
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
      exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ih j hj⟩)

def written := xs.map Pattern.hole ++ E.flatMap fun e => terms e.lhs ++ terms e.rhs

theorem variable_mem {x : V} (m : x ∈ xs) : .hole x ∈ written E xs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨x,m,rfl⟩)

theorem sides {e : Eqn rank V} (m : e ∈ E) :
    e.lhs ∈ written E xs ∧ e.rhs ∈ written E xs :=
  ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,m,List.mem_append_left _ (self _)⟩),
   List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,m,List.mem_append_right _ (self _)⟩)⟩

theorem child {g : S} {args : Fin (rank g) → Pattern rank V}
    (h : .node g args ∈ written E xs) (i : Fin (rank g)) : args i ∈ written E xs := by
  rcases List.mem_append.mp h with var | equation
  · obtain ⟨_,_,eq⟩ := List.mem_map.mp var
    cases eq
  obtain ⟨e,m,h⟩ := List.mem_flatMap.mp equation
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨e,m,?_⟩
  rcases List.mem_append.mp h with left | right
  · exact List.mem_append_left _ (children _ left i)
  · exact List.mem_append_right _ (children _ right i)

end JCA.Rational.Closure
