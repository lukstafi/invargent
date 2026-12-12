import JCA.DAG.Controls

namespace JCA.DAG.Sharing
open Certificate Controls

/-- Each level doubles the preceding subtree. -/
def tree : Nat → Term rank 1
  | 0 => .node 0 Fin.elim0
  | d+1 => .node 1 (fun _ => tree d)

@[simp] theorem tree_sub (d : Nat) (b : Bodies rank 1) : (tree d).sub b = tree d := by
  induction d with
  | zero => rw [tree,Pattern.sub]; congr 1; funext i; exact Fin.elim0 i
  | succ d ih => simp [tree,Pattern.sub,ih]

theorem tree_closed (d : Nat) (i : Fin 1) : ¬ (tree d).occurs i := by
  induction d with
  | zero => rintro ⟨j,_⟩; exact Fin.elim0 j
  | succ d ih => rintro ⟨_,h⟩; exact ih h

theorem tree_nodes (d : Nat) (η : Inputs rank 1) :
    ((tree d).eval η).nodes + 1 = 2^(d+1) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [tree,Pattern.eval,Tree.nodes]
    change (List.ofFn (n := 2) fun _ => ((tree d).eval η).nodes).sum + 1 + 1 = _
    rw [Nat.pow_succ,← ih]
    simp [List.ofFn_succ]
    omega

def gate {m : Nat} (i : Fin m) : Gate rank (Fin 1) (Fin m) :=
  if i.val = 0 then .node 0 Fin.elim0
  else .node 1 (fun _ => ⟨i.val-1,by omega⟩)

theorem denotes_gate {m : Nat} (i : Fin m) :
    tree i.val = (gate i).term (fun j => tree j.val) := by
  obtain ⟨_|d,h⟩ := i
  · simp [gate,Gate.term,tree]
    funext j; exact Fin.elim0 j
  · simp [gate,Gate.term,tree]

def answer (d : Nat) : Plan rank 1 (d+1) :=
  ⟨tableOf gate,Vector.ofFn (fun _ => Fin.last d)⟩

theorem answer_realizes (d : Nat) : (answer d).Realizes (fun _ => tree d) := by
  refine ⟨fun j => tree j.val,fun i => ?_,fun i => ?_⟩
  · rw [answer,read_tableOf,← denotes_gate]
  · simp [answer,get_ofFn]

def target (d : Nat) : Constraint rank (Fin 1) := [⟨.hole 0,tree d⟩]

def problem (d : Nat) : Problem rank 1 (d+2) :=
  ⟨tableOf fun i => if i.val = d+1 then .input 0 else gate i,
    [],[(Fin.last (d+1),⟨d,by omega⟩)]⟩


theorem represents (d : Nat) : (problem d).Represents [] (target d) := by
  let t : Fin (d+2) → Term rank 1 := fun i => if i.val = d+1 then .hole 0 else tree i.val
  refine ⟨t,?_,rfl,?_⟩
  · intro i
    rw [problem,read_tableOf]
    by_cases last : i.val = d+1
    · simp [last,t,Gate.term]
    · simp only [if_neg last]
      have eq : (gate i).term t = (gate i).term (fun j => tree j.val) := by
        unfold gate
        split
        · rw [Gate.term,Gate.term]
          congr 1
          funext j; exact Fin.elim0 j
        · rw [Gate.term,Gate.term]
          congr 1
          funext _
          exact if_neg (show i.val - 1 ≠ d + 1 by omega)
      rw [eq,← denotes_gate]
      exact if_neg last
  · simp [readEdges,problem,t,target]

theorem accepts (d : Nat) : check #v[false] (problem d) (answer d) := by
  rw [check_iff_of_realizes alphabet _ (represents d) (answer_realizes d)]
  constructor
  · constructor
    · intro j h
      have e : j = 0 := by omega
      subst j
      exact False.elim (by exact Bool.false_ne_true h)
    · intro _ _ i h; exact False.elim (tree_closed _ i h)
  · unfold Checks
    rw [← check_iff alphabet]
    refine ⟨⟨fun _ => alphabet.base,by simp [Holds]⟩,fun η _ => ?_⟩
    simp [target,Holds,Eqn.map,Pattern.sub]

/-- Every accepted plan must unfold to exponentially many nodes. -/
theorem forced (d : Nat) {k : Nat} {B : Plan rank 1 k} {b : Bodies rank 1}
    (rep : B.Realizes b) (ok : check #v[false] (problem d) B) (η : Inputs rank 1) :
    ((b 0).eval η).nodes + 1 = 2^(d+1) := by
  obtain ⟨_,solved⟩ := (check_iff_of_realizes alphabet _ (represents d) rep).mp ok
  unfold Checks at solved
  rw [← check_iff alphabet] at solved
  have h := solved.2 η (by simp [Holds])
  simp [target,Holds,Eqn.map,Pattern.sub] at h
  rw [h,tree_nodes]

end JCA.DAG.Sharing
