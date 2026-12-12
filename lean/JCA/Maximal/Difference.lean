import JCA.Maximal.Columns

namespace JCA.Maximal.Samples
open Pattern

variable {S X Y I : Type} {rank : S → Nat} {n : Nat}
    {Q : Tuple rank n X} {tests : I → X → Tree rank}

theorem reconstruction [Nonempty I] [DecidableEq S] (A : Alphabet rank)
    (s : Separates Q tests) (i : I) (is : List I) (all : ∀ j, j ∈ i :: is) :
    inst (combine (ground (row Q (tests i))) (is.map fun j => ground (row Q (tests j)))) =
      inst Q := by
  let P := combine (ground (row Q (tests i))) (is.map fun j => ground (row Q (tests j)))
  have iff (H : Type) (T : Tuple rank n H) : Above (inst T) (inst P) ↔ Above (inst T) (inst Q) := by
    unfold P
    rw [covers_iff A s T,combine_iff A]
    simp only [List.forall_mem_cons,List.forall_mem_map,ground_iff A.base]
    refine ⟨?_,fun h => ⟨h i,fun j _ => h j⟩⟩
    intro h j
    rcases List.mem_cons.mp (all j) with rfl | m
    · exact h.1
    · exact h.2 j m
  exact ((iff _ P).mp (.refl _)).eq ((iff _ Q).mpr (.refl _))

variable [DecidableEq S] [DecidableEq Y] (base : Tree rank) (P : Tuple rank n Y)

/-- Look for an explicit row accepted by Q but not P. -/
def difference (Q : Tuple rank n X) (tests : I → X → Tree rank) (is : List I) :=
  (is.map fun i => row Q (tests i)).find? fun g => !Maximal.covers base P (ground g)

theorem difference_some (A : Alphabet rank) {is : List I} {g}
    (yes : difference base P Q tests is = some g) : inst Q g ∧ ¬ inst P g := by
  have test := List.find?_some yes
  have mem := List.mem_of_find?_eq_some yes
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  refine ⟨⟨tests i,fun _ => rfl⟩,?_⟩
  intro good
  have hit := (Maximal.covers_iff A base ..).mpr ((ground_iff A.base ..).mpr good)
  rw [hit] at test
  contradiction

theorem difference_none [Nonempty I] (A : Alphabet rank) (s : Separates Q tests)
    {is : List I} (all : ∀ i, i ∈ is) :
    difference base P Q tests is = none ↔ Above (inst P) (inst Q) := by
  rw [difference,List.find?_eq_none,covers_iff A s P]
  simp only [List.forall_mem_map,Bool.not_eq_true',Bool.not_eq_false,
    Maximal.covers_iff A,ground_iff base,all,forall_const]

end JCA.Maximal.Samples
