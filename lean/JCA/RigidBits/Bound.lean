import JCA.RigidBits.Size
import JCA.RigidBits.Reduction
import JCA.RigidCode.RuleBound

namespace JCA.RigidBits
open Chains Turing
open RigidCode (Instance)

theorem nodes_eq {X : Type} (t : Data X) : nodes t = t.nodes := by
  induction t <;> simp_all [nodes,Data.nodes]

private theorem rule_count (H : List (Hyp Unit)) :
    ((H.flatMap fun p => [p.1,p.2]).flatMap subterms).length = written H := by
  induction H <;> simp_all [Nat.add_assoc,List.flatMap_append,written,RigidCode.subterms_nodes,nodes_eq]

def rowWidth (I : Instance) (b : Bool) := width (I.rules b,I.lhs b,I.rhs b)

private theorem roster_volume (I : Instance) (bs : List Bool) :
    (bs.map (rowWidth I)).sum =
      ((bs.flatMap fun b => [I.lhs b,I.rhs b]).flatMap subterms).length +
      (((bs.flatMap I.rules).flatMap fun p => [p.1,p.2]).flatMap subterms).length +
      bs.length + (bs.flatMap I.rules).length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp only [rowWidth,width,List.flatMap_cons,List.flatMap_append,
      List.length_cons,List.length_append,List.cons_append,List.nil_append,
      rule_count,RigidCode.subterms_nodes,nodes_eq]
    omega

theorem written_roster (I : Instance) :
    I.writtenSize = (I.goals.items.map (rowWidth I)).sum +
      I.constants.items.length + I.variables.items.length := by
  rw [roster_volume,System.writtenSize,System.goalsWritten,System.sidesWritten,System.rulesWritten]
  omega

/-- The format omits the three fixed names and all redundant entries
    from the covers, but retains every hypothesis occurrence. -/
theorem normalized_volume (I : Instance) :
    (normalize I).writtenSize = volume I + 3 := by
  rw [written_roster]
  change ([width (fields I).1,width (fields I).2] : List Nat).sum + 1 + 2 = _
  simp [volume,Nat.add_assoc]

private theorem covered (f : Bool → Nat) (bs : List Bool) (h : false ∈ bs) (k : true ∈ bs) :
    f false + f true ≤ (bs.map f).sum := by
  cases bs with
  | nil => cases h
  | cons b bs =>
    rw [List.map_cons,List.sum_cons]
    cases b
    · exact Nat.add_le_add_left (JCA.in_sum (List.mem_map_of_mem (by simpa using k : true ∈ bs))) _
    · rw [Nat.add_comm]
      exact Nat.add_le_add_left (JCA.in_sum (List.mem_map_of_mem (by simpa using h : false ∈ bs))) _

theorem volume_le (I : Instance) : volume I ≤ I.writtenSize := by
  rw [written_roster]
  have h := covered (rowWidth I) I.goals.items (I.goals.complete _) (I.goals.complete _)
  change rowWidth I false + rowWidth I true ≤ _
  omega

theorem written_bound (I : Instance) : (pack I).length ≤ 2 * I.writtenSize + 2 :=
  Nat.le_trans (bounds I).2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (volume_le _)) _)

def bitBound (q a n : Nat) := 2 * RigidCode.bound q a n + 2

theorem question_bound {Q A : Type} [DecidableEq Q] [DecidableEq A] (M : Machine Q A)
    (qs : Binary.Cover Q) (as : Binary.Cover A) (w : List A) :
    (pack (RigidCode.question M qs as w)).length ≤
      bitBound qs.items.length as.items.length w.length :=
  Nat.le_trans (written_bound _) (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (RigidCode.question_bound M qs as w)) _)

theorem reduce_bound (p : Diagonal.Program) : (reduce p).length ≤
    bitBound p.statesCover.items.length p.alphabet.items.length (p.word p.encode).length :=
  question_bound p.machine p.statesCover p.alphabet _

end JCA.RigidBits
