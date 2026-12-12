import JCA.BitRun.Certificate

namespace JCA.BitRun.Controls
open Words

def rank (b : Bool) := if b then 1 else 0
def alphabet : Alphabet rank := ⟨.node false Fin.elim0,false,true,Bool.false_ne_true⟩
def letter : Letter rank := ⟨true,rfl⟩
theorem mono (b : Bool) : rank b ≤ 1 := by cases b <;> decide
local instance : Subsingleton (Letter rank) := by
  have same (x : Letter rank) : x.val = true := by
    obtain ⟨b,h⟩ := x
    cases b <;> first | rfl | contradiction
  exact ⟨fun x y => Subtype.ext ((same x).trans (same y).symm)⟩

def k : Pattern rank (Fin 0) := .node false Fin.elim0
def D (_ : Unit) : Constraint rank (Fin 0) := []
def C (b : Bool) (_ : Unit) : Constraint rank (Fin 0) := [⟨k,if b then k else step letter k⟩]

def sat (b : Bool) := execute (fun _ => False) mono [false,true] [()] D (C b)
def words (b : Bool) := singleExecute (fun _ => False) mono [false,true] [()] D (C b) letter

theorem boundary (b : Bool) : HasAnswer D (C b) ↔ b = true := by
  constructor
  · rintro ⟨H,E,h⟩
    obtain ⟨⟨v,m,_⟩,imp⟩ := h ()
    have eq := imp v m (by simp [D,Holds]) _ (.head _)
    cases b with
    | false => exact (Bool.false_ne_true (Tree.node.inj eq).1).elim
    | true => rfl
  · rintro rfl
    exact ⟨Empty,[],fun _ =>
      ⟨⟨Fin.elim0,⟨Empty.elim,by simp [Holds]⟩,by simp [D,Holds]⟩,by simp [C,Holds]⟩⟩

theorem sat_ok (b : Bool) : ThreeSAT.Sat (sat b).1 ↔ b = true :=
  (plain_reduction mono [false,true] [()] D (C b) alphabet
    (by decide) (fun _ => by simp)).2.2.trans (boundary b)

theorem words_ok (b : Bool) : Solvable (words b).1.2 ↔ b = true :=
  (single_plain mono [false,true] [()] D (C b) letter alphabet
    (by decide) (fun _ => by simp)).2.2.trans (boundary b)

def counts (b : Bool) :=
  let s := sat b
  let w := words b
  (s.1.length,s.2,w.1.1,w.1.2.length,GuardRun.cells w.1,w.2)

/-- Matching a clause suffix requires looking beyond the first literal. -/
def prefixSearch :=
  let p : Unary.Guarded.Node Empty Empty Nat := .suffix [(7,true),(8,false)]
  let q : Unary.Guarded.Node Empty Empty Nat := .suffix [(7,true),(9,false)]
  lookup q [p,q,p]

theorem suffix_scan : (prefixSearch.result,prefixSearch.ticks) = (1,15) := by rfl

def oneClause :=
  Word.compile () [((1,true),(1,false),(2,true))]

theorem single_count : (oneClause.result.1,oneClause.result.2.length,oneClause.ticks) =
    (10,4,460) := by rfl

set_option maxRecDepth 4096 in
theorem measured : ((sat true).1.length,(sat true).2) = (22,4066) := by rfl

def table := Unary.CNF.tape 66 (fun i => decide (i ∈ [3,6,8,24,26]))
def replay (bs : List Bool) := verify (fun _ => False) mono [false,true] [()] D (C true) bs

def casesRun :=
  [replay table,replay (true :: table.tail),replay table.tail,
    replay (table ++ List.replicate 10000 false)]

set_option maxRecDepth 4096 in
theorem replay_ok : replay table = (true,4888) := by rfl

def disjunction : ThreeSAT.Formula Nat := [((0,true),(1,true),(2,true))]

theorem one_true : record (Check.verify disjunction [false,false,true]) = (true,45) := by rfl
theorem all_false : record (Check.verify disjunction [false,false,false]) = (false,45) := by rfl

theorem excess (tail : List Bool) :
    record (Check.verify disjunction (false :: false :: true :: false :: tail)) = (false,12) := by
  rfl

end JCA.BitRun.Controls
