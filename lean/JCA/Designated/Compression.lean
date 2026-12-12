import JCA.Designated.Short

namespace JCA.Designated
open Pattern Marks

variable {S B : Type} {rank : S → Nat} {n : Nat}
    {U T : Mask n} {R : Read n B} {E : Matrix rank n B}
    [DecidablePred T] [DecidableEq B] [DecidableEq S]
    (base : Tree rank)

theorem preserved (w : Witness rank n B) (G : Var n B → Pattern rank (Var n B))
    (ok : Generic U T R E w G) {ts : List (Pattern rank (Var n B))}
    (cover : syntaxNodes E ⊆ ts) :
    let M := ts.map (sub (values T w G))
    Generic U T R E (fun i => rebuild base M G (w i)) (fun x => shrink base M (G x)) := by
  intro M
  obtain ⟨allowed,scope,h⟩ := ok
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · intro i hi x occursIn
    exact allowed i hi x (rebuild_scope _ _ _ occursIn)
  · intro x hx
    simp only [scope.1 x hx,rigid]
  · intro x hx y occ
    simp only [shrink_eq] at occ
    exact scope.2 _ hx y (rebuild_scope _ _ _ occ)
  · have eq :
        values T (fun i => rebuild base M G (w i)) (fun x => shrink base M (G x)) =
          fun x => shrink base M (values T w G x) := by
      funext x
      cases x with
      | inr => rfl
      | inl i =>
        simp only [values,replace]
        split
        · exact commute ..
        · rfl
    rw [eq]
    exact Marks.unifies base h cover

attribute [local instance] Decision.termEq

def protectedTerms (E : Matrix rank n B) := Decision.distinct (syntaxNodes E)

def bound (E : Matrix rank n B) :=
  (protectedTerms E).length + Decision.height (lift (X := Var n B) base)

def alphabet (E : Matrix rank n B) := letters base (protectedTerms E)

/-- The witness bound counts each distinct written constructor subtree
    once, then adds the base height. It applies to the original witness
    bodies, before substituting any values for the moves they read. -/
theorem small (A : Alphabet rank) (ok : Leading U T R E) :
    ∃ w, With U T R E w ∧ ∀ i, Decision.height (w i) ≤ bound base E ∧
      UsesOnly (alphabet base E) (w i) := by
  obtain ⟨w,G,h⟩ := (leading_generic U T R E A).mp ok
  have cover : syntaxNodes E ⊆ protectedTerms E :=
    fun _ mem => (Decision.mem_distinct ..).mpr mem
  have shrunk := preserved base w G h cover
  let M := (protectedTerms E).map (sub (values T w G))
  refine ⟨fun i => rebuild base M G (w i),(with_iff U T R E A _).mpr ⟨_,shrunk⟩,?_⟩
  intro i
  refine ⟨?_,?_⟩
  · simpa only [bound,M,List.length_map] using Marks.depth base G M (w i)
  · exact Marks.alphabet base G _ (fun t mem =>
      listed E t ((Decision.mem_distinct ..).mp mem)) (values T w G) _

end JCA.Designated
