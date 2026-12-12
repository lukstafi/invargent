import Std

namespace JCA.RationalTrees

abbrev Idx := Fin 16

def up (i j : Idx) := j.val = i.val ∨ j.val = (i.val + 1) % 16
def down (i j : Idx) := j.val = (i.val + 3) % 16 ∨ j.val = (i.val + 7) % 16
def near (i j : Idx) := up i j ∨ down i j
def bridge (j : Idx) := j.val % 8 < 4

instance (i j : Idx) : Decidable (up i j) := by unfold up; infer_instance
instance (i j : Idx) : Decidable (down i j) := by unfold down; infer_instance
instance (i j : Idx) : Decidable (near i j) := by unfold near; infer_instance
instance (j : Idx) : Decidable (bridge j) := by unfold bridge; infer_instance

theorem up_ne_down {i j : Idx} : up i j → ¬ down i j := by
  unfold up down
  omega

/-- Offsets 0, 1, 3, 7 have distinct ordered differences modulo 16.
    The two up edges arriving at j share no other target. -/
theorem up_pair (j : Idx) :
    ∃ i k, i ≠ k ∧ up i j ∧ up k j ∧ ∀ y, near i y → near k y → y = j := by
  refine ⟨j,⟨(j.val+15)%16,by omega⟩,?_,Or.inl rfl,Or.inr ?_,?_⟩
  · intro eq
    have h : j.val = (j.val+15)%16 := congrArg Fin.val eq
    omega
  · change j.val = ((j.val+15)%16+1)%16
    omega
  · simp only [near,up,down,Fin.ext_iff]
    intro y
    omega

/-- Of the two down edges into i exactly one starts at a bridge.
    Its other neighbour cannot also reach the other source. -/
theorem down_pair (i : Idx) :
    ∃ j k, j ≠ k ∧ down i j ∧ down i k ∧ bridge j ∧ ¬bridge k ∧
      ∀ x, near x j → near x k → x = i := by
  let a : Idx := ⟨(i.val+3)%16,by omega⟩
  let b : Idx := ⟨(i.val+7)%16,by omega⟩
  have ne : a ≠ b := by
    intro eq
    have h : (i.val+3)%16 = (i.val+7)%16 := congrArg Fin.val eq
    omega
  have left : down i a := Or.inl rfl
  have right : down i b := Or.inr rfl
  have unique : ∀ x, near x a → near x b → x = i := by
    simp only [near,up,down,Fin.ext_iff,a,b]
    intro x
    omega
  have alt : bridge a ↔ ¬bridge b := by simp only [bridge,a,b]; omega
  by_cases h : bridge a
  · exact ⟨a,b,ne,left,right,h,alt.mp h,unique⟩
  · exact ⟨b,a,Ne.symm ne,right,left,Classical.byContradiction (fun no => h (alt.mpr no)),
      h,fun x y z => unique x z y⟩

end JCA.RationalTrees
