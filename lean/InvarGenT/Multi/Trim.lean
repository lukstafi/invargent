import InvarGenT.Multi.DirectCorrect
import InvarGenT.Multi.SingleUse

/- Eliminate neutral and absorbing constants before validating a pure
   witness. Split the cleanup across both lattice operations by duality. -/
namespace InvarGenT.Lattice.Multi
variable {p : Order}

namespace Trim

def combine (b : Bool) (l r : Tree p) : Tree p :=
  let unit := if b then Tree.top else Tree.bot
  let zero := if b then Tree.bot else Tree.top
  if l = unit then r else if r = unit then l
  else if l = zero ∨ r = zero then zero
  else if b then .meet l r else .join l r

theorem value (b : Bool) (v : Point p) (l r : Tree p) :
    v.val (combine b l r) = if b then v.val l && v.val r else v.val l || v.val r := by
  cases b <;> simp only [combine,Bool.false_eq_true,if_false,if_true]
  all_goals
    split
    · subst l
      cases v.val r <;> rfl
    split
    · subst r
      simp [Point.val,Tree.eval,Point.atBit,boolDL]
    split
    · rename_i hit
      rcases hit with rfl | rfl
      all_goals simp [Point.val,Tree.eval,Point.atBit,boolDL]
    · rfl

theorem scope (b : Bool) (s : List Name) {l r : Tree p}
    (left : l.InScope s) (right : r.InScope s) : (combine b l r).InScope s := by
  cases b <;> simp only [combine,Bool.false_eq_true,if_false,if_true]
  all_goals split <;> try assumption
  all_goals split <;> try assumption
  all_goals split <;> simp [Tree.InScope,Tree.reads,List.forall_mem_append] at * <;>
    exact fun y h => h.elim (left y) (right y)

def trim : Tree p → Tree p
  | .meet l r => combine true (trim l) (trim r)
  | .join l r => combine false (trim l) (trim r)
  | t => t

theorem same (v : Point p) (t : Tree p) : v.val (trim t) = v.val t := by
  induction t with
  | meet l r ih jh | join l r ih jh => rw [trim,value,ih,jh]; rfl
  | _ => rfl

theorem preserves (s : List Name) (t : Tree p) (ok : t.InScope s) : (trim t).InScope s := by
  induction t with
  | meet l r ih jh | join l r ih jh =>
    simp only [Tree.InScope,Tree.reads,List.forall_mem_append] at ok
    exact scope _ _ (ih ok.1) (jh ok.2)
  | _ => exact ok

open Task

private theorem combine_size (b : Bool) (l r : Tree p) :
    treeNodes (combine b l r) ≤ treeNodes l + treeNodes r + 1 := by
  cases b <;> simp only [combine,Bool.false_eq_true,if_false,if_true]
  all_goals split <;> try omega
  all_goals split <;> try omega
  all_goals split <;> simp [treeNodes]

theorem smaller (t : Tree p) : treeNodes (trim t) ≤ treeNodes t := by
  induction t with
  | meet l r ih jh | join l r ih jh =>
    rw [treeNodes,trim]
    exact Nat.le_trans (combine_size ..) (Nat.add_le_add_right (Nat.add_le_add ih jh) _)
  | _ => exact Nat.le_refl _

private theorem combine_nodes (b : Bool) (l r u : Tree p)
    (m : u ∈ nodes (combine b l r)) :
    u = combine b l r ∨ u ∈ nodes l ∨ u ∈ nodes r := by
  cases b <;> simp only [combine,Bool.false_eq_true,if_false,if_true] at *
  all_goals
    split at m <;> try exact .inr (.inr m)
    split at m <;> try exact .inr (.inl m)
    split at m
    · left; simpa only [*,if_false,if_true,nodes,List.mem_singleton] using m
    · simpa only [*,if_false,if_true,nodes,List.mem_cons,List.mem_append] using m

theorem image (s u : Tree p) (m : u ∈ nodes (trim s)) :
    ∃ w ∈ nodes s, trim w = u := by
  induction s with
  | meet l r ih jh | join l r ih jh =>
    rw [trim] at m
    rcases combine_nodes _ _ _ _ m with top | a | b
    · exact ⟨_,.head _,top.symm⟩
    · obtain ⟨w,hit,eq⟩ := ih a
      exact ⟨w,.tail _ (List.mem_append_left _ hit),eq⟩
    · obtain ⟨w,hit,eq⟩ := jh b
      exact ⟨w,.tail _ (List.mem_append_right _ hit),eq⟩
  | _ => exact ⟨_,.head _,(List.mem_singleton.mp m).symm⟩

end Trim

namespace Task
variable (D : Task p)

def trimmed (d : Direction) : Terms p := fun x => Trim.trim (D.direct d x)

theorem trimmed_scope {d : Direction} (h : D.Pure d) : D.Scoped (D.trimmed d) :=
  fun x hx => Trim.preserves _ _ (D.direct_scope h x hx)

theorem trimmed_iff {d : Direction} (r : Reading) (h : D.Pure d) :
    D.validate r (D.trimmed d) ↔ D.Solvable r := by
  rw [← D.direct_iff r h,validate_iff,validate_iff]
  by_cases live : r.Live D.pre
  · rw [← D.local_iff live,← D.local_iff live]
    simp only [Local,trimmed,Trim.same]
  · exact iff_of_true (D.vacuous live _) (D.vacuous live _)

theorem trimmed_expanded {d : Direction} {k : Nat} (one : D.SingleUse d k) (x : Name) :
    treeNodes (D.trimmed d x) ≤ D.hidden.length*k+1 :=
  Nat.le_trans (Trim.smaller _) (D.expanded_direct one x)

theorem trimmed_size (d : Direction) :
    ∃ pool : List (Tree p), pool.Nodup ∧ Contains pool (D.trimmed d) ∧
      pool.length ≤ 1 + D.hidden.length * D.layerCost d := by
  obtain ⟨xs,_,all,bound⟩ := D.direct_size d
  refine ⟨unique (xs.map Trim.trim),nodup_unique _,?_,?_⟩
  · intro x u m
    obtain ⟨w,hit,eq⟩ := Trim.image _ _ m
    exact (mem_unique ..).mpr (List.mem_map.mpr ⟨_,all x w hit,eq⟩)
  · apply Nat.le_trans (unique_length _)
    rwa [List.length_map]

end Task
end InvarGenT.Lattice.Multi
