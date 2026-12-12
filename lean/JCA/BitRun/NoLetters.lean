import JCA.BitRun.Single

namespace JCA.BitRun.NoLetters
open Words

def rank (_ : Bool) := 0
def alphabet : Alphabet rank := ⟨.node false Fin.elim0,false,true,Bool.false_ne_true⟩
theorem mono (b : Bool) : rank b ≤ 1 := Nat.zero_le _
local instance : Subsingleton (Letter rank) := ⟨fun a => nomatch a.2⟩

def k (b : Bool) : Pattern rank (Fin 0) := .node b Fin.elim0
def D (_ : Unit) : Constraint rank (Fin 0) := []
def C (_ : Unit) : Constraint rank (Fin 0) := [⟨k true,k false⟩]

def sat := execute (fun _ => False) mono [false,true] [()] D C
def output := singleExecute (fun _ => False) mono [false,true] [()] D C ()

theorem clash : ¬HasAnswer D C := by
  rintro ⟨H,E,h⟩
  obtain ⟨⟨v,m,_⟩,imp⟩ := h ()
  have eq := imp v m (by simp [D,Holds]) _ (.head _)
  exact Bool.false_ne_true (Tree.node.inj eq.symm).1

theorem rejected : ¬ThreeSAT.Sat sat.1 :=
  mt (plain_reduction mono [false,true] [()] D C alphabet
    (by decide) (fun _ => by simp)).2.2.mp clash

theorem rejectedWithTarget : ¬Solvable output.1.2 :=
  mt (single_plain mono [false,true] [()] D C () alphabet
    (by decide) (fun _ => by simp)).2.2.mp clash

def counts := (sat.1.length,sat.2,output.1.1,GuardRun.cells output.1,output.2)

end JCA.BitRun.NoLetters
