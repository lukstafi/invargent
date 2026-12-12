import JCA.Designated.Sites
import JCA.Decision.Active

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    {M : List (Term rank n)} {E D C : System rank n} {μ σ : Bodies rank n}
    {η : Inputs rank n}

theorem equations (R : Rebuild μ M) (h : Unifies E μ) :
    Unifies (applyAll R.change E) R.ν := by
  intro e m
  obtain ⟨a,mem,rfl⟩ := List.mem_map.mp m
  simp only [applyEq,R.eval,h a mem]

theorem wins (A : Alphabet rank) {I : Information (Fin n)}
    (R : Rebuild μ M) (shrinks : ∀ t i, occurs i (R.shrink t) → occurs i t)
    (mgu : MGU E μ) (win : I.Wins E) : I.Wins (applyAll R.change E) := by
  have scope := Information.necessary A mgu win
  refine wins_of_projection A.base ?_ ?_ (equations R mgu.unifies)
  · intro i hi
    obtain ⟨p,eq,uniq,seen⟩ := scope i hi
    have copy (j) (hj : I.source j) : R.ν j = μ j := by
      obtain ⟨_,h,_⟩ := scope j hj
      rw [R.inputs,h,R.rigid]
    refine ⟨p,(copy _ hi).trans eq,fun j hj h => uniq j hj ((copy _ hj).symm.trans h),?_⟩
    intro j hj o
    rw [R.inputs] at o
    exact seen j hj (shrinks _ _ o)
  · intro i
    refine (congr_sub _ ?_).trans (sub_id _)
    intro j o
    rw [R.inputs] at o
    have free := Decision.Active.recover_id (shrinks _ _ o) (mgu.idempotent _)
    rw [R.inputs,free,R.rigid]

theorem replay (A : Alphabet rank) (W : Written D C) (R : Rebuild μ M)
    {h : Bodies rank n} (ptr : Pointers μ h) (mgu : MGU (E ++ D) μ)
    (active : Holds (E ++ D) η) (imp : ∀ t, Holds E t → Holds D t → Holds C t)
    (fixed : ∀ t ∈ W.nodes, R.change t = t)
    (force : ∀ θ, Satisfies R.change θ (E ++ D) → Follows R.change θ h) :
    (∃ θ, Holds (applyAll R.change E) θ ∧ Holds D θ) ∧
      (∀ θ, Holds (applyAll R.change E) θ → Holds D θ → Holds C θ) := by
  have eq {F : System rank n} (part : Contains W.nodes F) (θ) :
      Satisfies R.change θ F ↔ Holds F θ := by
    simp only [Satisfies,Holds]
    apply forall_congr'
    intro e
    apply forall_congr'
    intro m
    rw [fixed _ (part _ m).1,fixed _ (part _ m).2]
  have new (θ) : Holds (applyAll R.change E) θ ∧ Holds D θ ↔
      Satisfies R.change θ (E ++ D) := by
    rw [← eq W.premise θ]
    simp only [Satisfies,List.forall_mem_append,Holds,applyAll,List.forall_mem_map,applyEq]
  refine ⟨⟨_,(new _).mpr (R.satisfied mgu.unifies η)⟩,?_⟩
  intro θ a d
  have goal : Unifies C μ := (mgu.entails A).mp fun t hit =>
    imp t (fun _ m => hit _ (List.mem_append_left _ m)) (fun _ m => hit _ (List.mem_append_right _ m))
  exact (eq W.goal θ).mp (R.transfer ptr (congrFun (mgu.ground active)) goal θ
    (force θ ((new θ).mp ⟨a,d⟩)))

def Shared (k : Nat) (E : System rank n) :=
  ∃ ts, Certificate.Closed ts ∧ sides E ⊆ ts ∧ ts.length ≤ k

def bound (n m L r : Nat) := Frontier.graphBound n r (siteBound n m L) (n+n)

theorem shared (z : Zero rank) {r m : Nat} (arity : ∀ g, rank g ≤ r)
    (marked : M.length ≤ m) (size : E.length ≤ n) :
    Shared (Frontier.graphBound n r m (n+n))
      (applyAll (Frontier.change z M (sides E) μ σ) E) := by
  have roots : (sides E).length ≤ n+n := by
    simp only [sides,List.length_append,List.length_map]
    exact Nat.add_le_add size size
  obtain ⟨ts,c,h,b⟩ := Frontier.compressed z M _ μ σ arity marked roots
  refine ⟨ts,c,?_,b⟩
  have eq (f : Term rank n → Term rank n) : sides (applyAll f E) = (sides E).map f := by
    simp only [sides,applyAll,List.map_map,List.map_append]
    rfl
  rw [eq]
  intro a ma
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp ma
  exact h t m

end JCA.Designated.DAG
