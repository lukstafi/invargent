import JCA.Constants.Encode

namespace JCA.Constants.Verifier
open DAG

variable {q n : Nat} {I : Type} {rank : Fin q → Nat}
    (is : List I) (D C : I → Constraint rank (Fin n))

def index (is : List I) (D : I → Constraint rank (Fin n)) := fun i => D (is.get i)

theorem count_index : count (index is D) = (is.map fun i => (D i).length).sum := by
  have same : (Family.rows is.length).map is.get = is := by
    apply List.ext_getElem
    · simp [Family.rows]
    intro i _ _
    simp [Family.rows,Space.fin]
  unfold count index
  congr 1
  exact (List.map_map (l := Family.rows is.length) (f := is.get)
    (g := fun i => (D i).length)).symm.trans (by rw [same])

theorem indexed_answers (cover : ∀ i, i ∈ is) (R : Relation rank (Fin n)) :
    Answers (index is D) (index is C) R ↔ Answers D C R := by
  constructor
  · intro ok i
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp (cover i)
    subst i
    exact ok j
  · exact fun ok j => ok (is.get j)

theorem indexed_prefix (cover : ∀ i, i ∈ is) (U : Fin n → Prop) :
    HasPrefixAnswer U (index is D) (index is C) ↔ HasPrefixAnswer U D C := by
  simp only [HasPrefixAnswer,indexed_answers is D C cover]

def encode (only : ∀ s, rank s = 0) (U : Fin n → Prop) [DecidablePred U] :=
  sourceOf only U (index is D) (index is C)

theorem encoded_prefix (only : ∀ s, rank s = 0) (A : Alphabet rank)
    (cover : ∀ i, i ∈ is) (U : Fin n → Prop) [DecidablePred U] :
    Language rank (encode is D C only U) ↔ HasPrefixAnswer U D C :=
  (source_iff only U _ _ A).trans (indexed_prefix is D C cover U)

theorem encoded_plain (only : ∀ s, rank s = 0) (A : Alphabet rank)
    (cover : ∀ i, i ∈ is) :
    Language rank (encode is D C only (fun _ => False)) ↔ HasAnswer D C :=
  (encoded_prefix is D C only A cover _).trans (plain_iff A D C).symm

end JCA.Constants.Verifier
