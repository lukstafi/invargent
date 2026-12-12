import JCA.Designated.Strong
import JCA.Designated.Present

namespace JCA.Designated.Separation
open Pattern

/-- ∀ k. ∃ z. ∀ u. Substitute for k and test it for escape. -/
abbrev U : Mask 3 := fun i => i ≠ 1
abbrev K : Mask 3 := fun i => i = 0

theorem last : Last U 2 := by
  unfold Last U
  decide

theorem late : ∀ k, K k → ¬ reflexive U 2 k := by decide

variable {S : Type} {rank : S → Nat} (g : S)

def goal (rank : S → Nat) (g : S) : System rank 3 :=
  [⟨hole 0,node g (fun _ => hole 2)⟩]

theorem yes (A : Alphabet rank) (mode : Rule) :
    HasTail U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g) := by
  let P : Fin 3 → Pattern rank (Fin 3) :=
    fun i => if i = 0 then node g (fun _ => hole 2) else hole i
  refine (tail_patterns U K (reflexive U) K mode _ _ A (fun i _ _ => refl U i)).mpr
    ⟨_,P,?_,fun _ => ⟨?_,?_⟩⟩
  · intro i hi
    have eq : i = 2 := by unfold retained U K at hi; omega
    subst i
    refine ⟨2,by simp [P],?_⟩
    intro j lt keep
    simp only [P,if_neg (show j ≠ 0 from keep),occurs]
    omega
  · exact ⟨_,⟨fun _ => A.base,fun _ => rfl⟩,by simp [Holds]⟩
  · rintro t ⟨θ,h⟩ _
    rw [funext h]
    simp [Holds,goal,P,eval]

theorem no (A : Alphabet rank) (nonempty : 0 < rank g) (mode : Rule)
    (pub : Comparison 3) (priv : Mask 3) :
    ¬ HasLead U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g)
      pub priv := by
  have restricted : Restricted K (goal rank g) := by
    intro i hi
    cases (show i = 0 from hi)
    obtain ⟨a,bad⟩ := A.avoid g
    refine ⟨a,?_⟩
    intro t ok eq
    exact bad _ (eq.symm.trans (ok _ (.head _)))
  intro yes
  obtain ⟨t,h⟩ := all_independent A last (by decide : ¬ K 2) (fun _ hk => hk)
    late restricted yes
  have row (x) : t 0 = Tree.node g (fun _ => x) := by
    have eq := h x _ (.head _)
    simpa [goal,eval,setAt] using eq
  obtain ⟨a,b,ne⟩ := Maximal.different A
  exact ne (congrFun (eq_of_heq (Tree.node.inj ((row a).symm.trans (row b))).2) ⟨0,nonempty⟩)

/-- Round 19 §5, extended to branching constructors and to the strong
    rule alone. The negative direction ranges over all presentations. -/
theorem separation (A : Alphabet rank) (nonempty : 0 < rank g) (mode : Rule)
    (pub : Comparison 3) (priv : Mask 3) :
    HasTail U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g) ∧
    ¬ HasLead U K (reflexive U) K mode (fun _ : Unit => []) (fun _ => goal rank g)
      pub priv := ⟨yes g A mode,no g A nonempty mode pub priv⟩

end JCA.Designated.Separation
