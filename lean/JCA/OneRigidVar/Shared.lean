import JCA.OneRigidVar.Collapse

/- Count reachable states using a shared input table. A table with
   k open nodes and k ground nodes yields at most 2k+1 local states,
   regardless of the sizes of the unfolded terms. -/
namespace JCA.OneRigidVar
open Chains TreeTest RigidBits.Congruence

variable {C I A : Type}

namespace Recognizer

def Covered (L : Recognizer C) (n : Nat) :=
  ∃ xs : List L.State, xs.length ≤ n ∧ ∀ t, L.machine.eval t ∈ xs

theorem covered_size (L : Recognizer C) : L.Covered L.size :=
  ⟨L.machine.states.items,Nat.le_refl _,fun _ => L.machine.states.complete _⟩

theorem covered_combine {L R : Recognizer C} {n m : Nat}
    (l : L.Covered n) (r : R.Covered m) (f) :
    (L.combine R f).Covered (n*m) := by
  obtain ⟨xs,hx,mx⟩ := l
  obtain ⟨ys,hy,my⟩ := r
  refine ⟨xs.flatMap (fun x => ys.map (x,·)),?_,fun t => ?_⟩
  · exact Nat.le_trans (Binary.Graph.length_flatMap _ _ _ (by intro x _; simpa using hy))
      (Nat.mul_le_mul_right _ hx)
  · have e : (L.combine R f).machine.eval t = (L.machine.eval t,R.machine.eval t) := by
      induction t with
      | leaf => rfl
      | fork l r ih jh => rw [Machine.eval,ih,jh]; rfl
    rw [e]
    exact List.mem_flatMap.mpr ⟨_,mx t,List.mem_map.mpr ⟨_,my t,rfl⟩⟩

/-- One representative for each reachable state covers the output
    and all its subtrees, even with repetitions in the original cover. -/
theorem chosen_bound (L : Recognizer C) {n : Nat} (c : L.Covered n) {t : Data C}
    (h : L.choose = some t) : ∃ xs, ClosedList xs ∧ t ∈ xs ∧ xs.length ≤ n := by
  obtain ⟨ss,len,mem⟩ := c
  letI := L.eq
  let M := L.machine
  let xs := ss.filterMap M.representative
  have same (x : Data C) : x ∈ xs ↔ x ∈ M.witnesses := by
    constructor
    · intro m
      obtain ⟨_,_,he⟩ := List.mem_filterMap.mp m
      exact M.representative_mem_witnesses he
    · intro m
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
      obtain ⟨u,hu⟩ := M.represented y.2
      have e := Anchor.unique M (M.representative_mem_witnesses hu)
        (List.mem_map.mpr ⟨_,hy,rfl⟩) (M.eval_representative hu)
      exact List.mem_filterMap.mpr ⟨_,mem y.2,hu.trans (congrArg some e)⟩
  exact ⟨xs,fun l r m => (M.closed_witnesses l r ((same _).mp m)).imp
    (same l).mpr (same r).mpr,(same _).mpr (L.chosen h).2,
    Nat.le_trans (List.length_filterMap_le _ _) len⟩

end Recognizer

theorem subterms_subset {xs : List (Data A)} (closed : ClosedList xs)
    {t : Data A} (m : t ∈ xs) : subterms t ⊆ xs := by
  induction t with
  | leaf => intro x e; obtain rfl := List.mem_singleton.mp e; exact m
  | fork l r ih jh =>
    intro y hy
    rcases List.mem_cons.mp hy with rfl|h
    · exact m
    · exact (List.mem_append.mp h).elim
        (fun e => ih (closed _ _ m).1 e) (fun e => jh (closed _ _ m).2 e)

theorem inst_subterms {xs : List (Term C Unit)} (closed : ClosedList xs)
    (base : C) {t : Term C Unit} (m : t ∈ xs) :
    subterms (inst (.leaf base) t) ⊆ xs.map (inst (.leaf base)) := by
  intro x hx
  induction t with
  | leaf i =>
    have e : x = inst (.leaf base) (.leaf i) := by
      cases i <;> exact List.mem_singleton.mp hx
    exact List.mem_map.mpr ⟨_,m,e.symm⟩
  | fork l r ih jh =>
    rcases List.mem_cons.mp hx with h|h
    · exact List.mem_map.mpr ⟨_,m,h.symm⟩
    · exact (List.mem_append.mp h).elim
        (fun e => ih (closed _ _ m).1 e) (fun e => jh (closed _ _ m).2 e)

variable {G : Goal C Unit} {k : Nat} (B : G.Input k)

include B in
theorem support_subset (base : C) :
    support G.rules (observations base G.lhs G.rhs) ⊆
      B.ground ++ B.terms.map (inst (.leaf base)) := by
  intro x hx
  obtain ⟨y,hy,m⟩ := List.mem_flatMap.mp hx
  rcases List.mem_append.mp hy with hyp | goal
  · obtain ⟨e,he,side⟩ := List.mem_flatMap.mp hyp
    apply List.mem_append_left
    apply subterms_subset B.closedGround _ m
    simp at side
    rcases side with rfl|rfl
    · exact B.left e he
    · exact B.right e he
  · apply List.mem_append_right
    simp [observations] at goal
    rcases goal with rfl|rfl
    · exact inst_subterms B.closed base B.lhs m
    · exact inst_subterms B.closed base B.rhs m

variable [DecidableEq C]

include B in
theorem goal_covered (cs : Binary.Cover C) (base : C) :
    (goal cs base G.rules G.lhs G.rhs).Covered (2*k+1) := by
  let E := observations base G.lhs G.rhs
  let pool := B.ground ++ B.terms.map (inst (.leaf base))
  refine ⟨none :: pool.map (eval G.rules E),?_,fun t => ?_⟩
  · simp only [List.length_cons,List.length_map,pool,List.length_append]
    have := B.termsBound
    have := B.groundBound
    omega
  · have eq : (goal cs base G.rules G.lhs G.rhs).machine.eval t = eval G.rules E t := by
      induction t with
      | leaf => rfl
      | fork l r ih jh => rw [Machine.eval,ih,jh]; rfl
    rw [eq]
    cases e : eval G.rules E t with
    | none => exact .head _
    | some j =>
      obtain ⟨u,m,rfl⟩ := origin G.rules E e
      exact .tail _ (List.mem_map.mpr ⟨u,support_subset B base m,eval_id G.rules E u m⟩)

variable (P : System I C Unit) (B' : P.Input k)

def inputAt (i : I) : (Goal.mk (P.rules i) (P.lhs i) (P.rhs i)).Input k where
  terms := B'.terms
  ground := B'.ground
  lhs := B'.lhs i
  rhs := B'.rhs i
  left := B'.left i
  right := B'.right i
  closed := B'.closed
  closedGround := B'.closedGround
  termsBound := B'.termsBound
  groundBound := B'.groundBound
  rules := B'.rules i

include B' in
theorem covered_conjunction (is : List I) :
    (conjunction P is).Covered ((2*k+1)^is.length) := by
  induction is with
  | nil => exact (Recognizer.all P.constants).covered_size
  | cons i is ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Recognizer.covered_combine (goal_covered (inputAt P B' i) P.constants P.base) ih _

include B' in
theorem solve_shared {t : Data C} (h : solve P = some t) :
    ∃ xs, ClosedList xs ∧ t ∈ xs ∧ xs.length ≤ (2*k+1)^P.goals.items.length :=
  (recognize P).chosen_bound (covered_conjunction P B' _) h

end JCA.OneRigidVar
