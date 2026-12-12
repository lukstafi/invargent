import JCA.GroundPin.Reduction

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable (A : Kit rank) (p : Int → Bool)

/-- Push the chosen bit down the first path, even after the actual
    example has ended. Every side argument restarts at height zero. -/
noncomputable def bump (v : Tree rank) : Int → Tree rank := by
  classical
  exact v.rec fun s _ ih k =>
    if eq : s = A.g then
      Tree.node s (fun i => ih i (if i = (eq.symm ▸ A.first) then k-1 else 0))
    else A.spine (p k).toNat

theorem bump_g (xs : Fin (rank A.g) → Tree rank) (k : Int) :
    bump A p (.node A.g xs) k =
      .node A.g (fun i => bump A p (xs i) (if i = A.first then k-1 else 0)) := by
  simp [bump]

theorem bump_stop {s : S} (ne : s ≠ A.g) (xs : Fin (rank s) → Tree rank) (k : Int) :
    bump A p (.node s xs) k = A.spine (p k).toNat := by
  simp [bump,ne]

theorem length_stop {s : S} (ne : s ≠ A.g) (xs : Fin (rank s) → Tree rank) :
    A.length (.node s xs) = 0 := by
  simp [GroundPin.Alphabet.length,ne]

theorem bump_length (v : Tree rank) (k : Int) :
    A.length (bump A p v k) = A.length v + (p (k - A.length v)).toNat := by
  induction v generalizing k with
  | node g xs ih =>
    by_cases eq : g = A.g
    · subst g
      rw [bump_g,A.length_node,if_pos rfl,ih,A.length_node]
      rw [show k - 1 - (A.length (xs A.first) : Int) =
        k - ((A.length (xs A.first)+1 : Nat) : Int) by omega]
      omega
    · rw [bump_stop A p eq,A.length_spine,length_stop A eq]
      simp

theorem bump_same (v : Tree rank) {k l : Int}
    (h : p (k - A.length v) = p (l - A.length v)) :
    bump A p v k = bump A p v l := by
  induction v generalizing k l with
  | node g xs ih =>
    by_cases eq : g = A.g
    · subst g
      rw [bump_g,bump_g]
      congr 1
      funext i
      split
      · subst i
        apply ih
        rw [A.length_node] at h
        have sub (z : Int) : z - 1 - (A.length (xs A.first) : Int) =
            z - ((A.length (xs A.first)+1 : Nat) : Int) := by omega
        rw [sub,sub,h]
      · rfl
    · rw [bump_stop A p eq,bump_stop A p eq]
      simp only [length_stop A eq,Int.ofNat_zero,Int.sub_zero] at h
      rw [h]

end JCA.PurePin
