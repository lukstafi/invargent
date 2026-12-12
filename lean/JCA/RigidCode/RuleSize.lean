import JCA.RigidCode.Reduction
import JCA.Chains.Occurrences

/- Count all occurrences in the unary numerals used by the
   one-constant representation. No sharing is assumed. -/
namespace JCA.RigidCode
open Chains
variable {C X I Y Z : Type}

theorem digit_nodes (a : Y) (k : Nat) : (digit a k).nodes = 2*k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [digit,Data.nodes,Data.nodes,ih]
    omega

theorem mark_nodes (a : Y) (k : Nat) : (mark a k).nodes = 2*k + 7 := by
  rw [mark,Data.nodes,digit_nodes,Data.nodes]
  omega

theorem cell_nodes (a : Y) (l r : Data Y) :
    (cell a l r).nodes = l.nodes + r.nodes + 5 := by
  rw [cell,Data.nodes,Data.nodes,digit_nodes]
  omega

variable (cs : Binary.Cover C) [DecidableEq C]

def factor := 2 * cs.items.length + 5

theorem mark_bound (a : Y) (c : C) : (mark a (cs.number c)).nodes ≤ factor cs := by
  have := cs.number_lt c
  rw [mark_nodes,factor]
  omega

theorem code_nodes (t : Data C) : (code cs t).nodes ≤ factor cs * t.nodes := by
  induction t with
  | leaf c => rw [code,Data.nodes,Nat.mul_one]; exact mark_bound cs () c
  | fork l r ih jh =>
    rw [code,cell_nodes,Data.nodes,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    have : 5 ≤ factor cs := by unfold factor; omega
    omega

theorem term_nodes (t : Term C X) : (term cs t).nodes ≤ factor cs * t.nodes := by
  induction t with
  | leaf a =>
    cases a with
    | inl c => rw [term,Data.nodes,Nat.mul_one]; exact mark_bound cs _ c
    | inr x => rw [term,Data.nodes,Data.nodes,Nat.mul_one]; unfold factor; omega
  | fork l r ih jh =>
    rw [term,cell_nodes,Data.nodes,Nat.mul_add,Nat.mul_one,Nat.mul_add]
    have : 5 ≤ factor cs := by unfold factor; omega
    omega

omit [DecidableEq C] in
theorem subterms_nodes (t : Data Y) : (subterms t).length = t.nodes := by
  induction t <;> simp_all [subterms,Data.nodes]

omit [DecidableEq C] in
private theorem forest (f : Data Y → Data Z) (k : Nat) (h : ∀ t, (f t).nodes ≤ k * t.nodes)
    (ts : List (Data Y)) :
    ((ts.map f).flatMap subterms).length ≤ k * (ts.flatMap subterms).length := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append,subterms_nodes,Nat.mul_add]
    exact Nat.add_le_add (h t) ih

variable (R : System I C X)

theorem goals_map : (compile R).goalsWritten = R.goalsWritten.map (term R.constants) := by
  simp [compile,System.goalsWritten,List.map_flatMap]

theorem rules_map : (compile R).rulesWritten =
    R.rulesWritten.map fun e => (code R.constants e.1,code R.constants e.2) := by
  simp [compile,System.rulesWritten,rules,List.map_flatMap]

theorem sides_map : (compile R).sidesWritten = R.sidesWritten.map (code R.constants) := by
  rw [System.sidesWritten,rules_map,System.sidesWritten]
  simp [List.flatMap_map,List.map_flatMap,Function.comp_def]

/-- The same factor bounds the entire system. The singleton alphabet
    counts once, and the number of hypotheses is unchanged. -/
theorem written_bound : (compile R).writtenSize ≤ factor R.constants * R.writtenSize := by
  let k := factor R.constants
  have h : 1 ≤ k := by unfold k factor; omega
  have one (x : Nat) : x ≤ k * x := by simpa using Nat.mul_le_mul_right x h
  have base : 1 ≤ R.constants.items.length := by
    have := R.constants.number_lt R.base
    omega
  rw [System.writtenSize,System.writtenSize,goals_map,sides_map,rules_map,List.length_map]
  change _ + _ + R.goals.items.length + 1 + R.variables.items.length + R.rulesWritten.length ≤ _
  simp only [Nat.mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (forest _ _ (term_nodes R.constants) _) (forest _ _ (code_nodes R.constants) _))
    (one _)) (Nat.le_trans base (one _))) (one _)) (one _)

end JCA.RigidCode
