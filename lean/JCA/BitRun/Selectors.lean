import JCA.BitRun.Words

namespace JCA.BitRun.Emit
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

/-- Each suffix is an existing tail of the input clause. Prefixing
    it with a name constructor does not copy the suffix. -/
def chain : (c : List (B × Bool)) →
    Feed (steps (A := A) (X := X) c) (97*c.length + 24)
  | [] => force (V := Node A X B) (.suffix []) false
  | l :: t => weaken (visit (append
      (truth (V := Node A X B) (.select l.2) (.flag l.1) (.suffix t) (.suffix (l :: t))) (chain t)))
      (by rw [List.length_cons]; omega)

def check (c : List (B × Bool)) : Feed (requireClause (A := A) (X := X) c) (97*c.length + 48) :=
  weaken (append (chain c) (force (V := Node A X B) (.suffix c) true)) (by omega)

def clauses : (cs : Words.CNF B) →
    Feed (cs.flatMap (requireClause (A := A) (X := X))) (97*cs.flatten.length + 49*cs.length + 1)
  | [] => Front.Stream.nil
  | c :: cs => weaken (visit (append (check c) (clauses cs)))
      (by rw [List.flatten_cons,List.length_append,List.length_cons]; omega)

/-- Each endpoint is read by testing for an empty list or one unknown.
    Even the default branch looks at only two list cells. -/
def link (W : Nat) (g : Words.Guard A X B) :
    Feed (Links.test W g) (49*W + 1) :=
  weaken (bits _ (fun i => condition (V := Node A X B) (.flag g.cond.1,g.cond.2)
    (.arith (Links.signal g.lhs i)) (.arith (Links.signal g.rhs i))) W)
    (by unfold scanCost; omega)

def links (W : Nat) : (gs : GuardList A X B) →
    Feed (gs.flatMap (Links.test W)) ((49*W+2)*gs.length + 1)
  | [] => Front.Stream.nil
  | g :: gs => weaken (visit (append (link W g) (links W gs)))
      (by rw [List.length_cons,Nat.mul_succ]; omega)

end JCA.BitRun.Emit
