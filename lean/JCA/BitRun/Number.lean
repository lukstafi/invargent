import JCA.BitRun.Comparison

namespace JCA.BitRun
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

abbrev Gates (A X B : Type) := Formula (Node A X B)

def mass (xs : List (Node A X B)) := (xs.map weight).sum

@[simp] theorem mass_cons (x : Node A X B) (xs) : mass (x :: xs) = weight x + mass xs := rfl

def payload (cs : Gates A X B) := mass (names cs)

@[simp] theorem payload_append (cs ds : Gates A X B) :
    payload (cs ++ ds) = payload cs + payload ds := by
  have add (xs ys : List (Node A X B)) : mass (xs ++ ys) = mass xs + mass ys := by
    induction xs with
    | nil => exact (Nat.zero_add _).symm
    | cons x xs ih => rw [List.cons_append,mass_cons,ih,mass_cons,Nat.add_assoc]
  simp only [payload,names,List.flatMap_append,add]

theorem payload_length (cs : Gates A X B) : 3 * cs.length ≤ payload cs := by
  have len (xs : List (Node A X B)) : xs.length ≤ mass xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih => rw [mass_cons,List.length_cons]; have := positive x; omega
  rw [← name_count]
  exact len _

private def put (c : Clause (Node A X B)) {cs : Gates A X B}
    (t : DAG.Run (names cs) (5*cs.length+1)) :
    DAG.Run (names (c :: cs)) (5*(c :: cs).length + 1) :=
  ⟨c.1.1 :: c.2.1.1 :: c.2.2.1 :: t.result,t.ticks + 5,
    by rw [t.correct]; rfl,by have := t.bound; rw [List.length_cons]; omega⟩

/-- Collect the three names of each clause in literal order. -/
def collect : (cs : Gates A X B) → DAG.Run (names cs) (5 * cs.length + 1)
  | [] => Run.unit []
  | c :: cs => put c (collect cs)

variable [DecidableEq A] [DecidableEq X] [DecidableEq B]

private def advance (x y : Node A X B) (ys : List (Node A X B))
    (next : Unit → DAG.Run (ys.idxOf x) (18 * mass ys + 1)) :
    DAG.Run ((y::ys).idxOf x) (18 * mass (y::ys) + 1) :=
    let eq := nodeEq y x
    if h : eq.result then
      ⟨0,eq.ticks+1,by rw [List.idxOf_cons,← eq.correct,h]; rfl,
        by have := eq.bound; rw [mass_cons]; omega⟩
    else
      let t := next ()
      ⟨t.result+1,eq.ticks+t.ticks+2,by
        rw [List.idxOf_cons,← eq.correct,Bool.eq_false_iff.mpr h,t.correct]; rfl,by
        have := eq.bound
        have := t.bound
        have := positive y
        rw [mass_cons]
        omega⟩

/-- Stop at the first equal wire. The comparison budget uses the pool
    entry, including its payload, exactly once per visited position. -/
def lookup (x : Node A X B) : (xs : List (Node A X B)) →
    DAG.Run (xs.idxOf x) (18 * mass xs + 1)
  | [] => Run.unit 0
  | y :: ys => advance x y ys fun _ => lookup x ys

def nameLit (xs : List (Node A X B)) (l : Literal (Node A X B)) :
    DAG.Run (xs.idxOf l.1,l.2) (18 * mass xs + 3) :=
  (lookup l.1 xs).both (Run.unit l.2) Prod.mk

def nameClause (xs : List (Node A X B)) (c : Clause (Node A X B)) :
    DAG.Run (rename xs.idxOf c) (54 * mass xs + 11) :=
  ((nameLit xs c.1).both ((nameLit xs c.2.1).both (nameLit xs c.2.2) Prod.mk) Prod.mk).weaken
    (by omega)

def label (xs : List (Node A X B)) : (cs : Gates A X B) →
    DAG.Run (cs.map (rename xs.idxOf)) ((54 * mass xs + 13) * cs.length + 1)
  | [] => Run.unit []
  | c :: cs => ((nameClause xs c).both (label xs cs) List.cons).visit.weaken
    (by rw [List.length_cons,Nat.mul_succ]; omega)

def labelCost (p n : Nat) := 5 * n + 1 + ((54 * p + 13) * n + 1)

def number (cs : Gates A X B) :
    DAG.Run (numbered cs) (labelCost (payload cs) cs.length) :=
  (collect cs).bind (fun xs => cs.map (rename xs.idxOf)) fun xs eq =>
    (label xs cs).weaken (by rw [eq]; exact Nat.le_refl _)

end JCA.BitRun
