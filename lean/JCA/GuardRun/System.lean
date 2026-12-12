import JCA.GuardRun.Switch

namespace JCA.GuardRun
open Words Normalize DAG
variable {A X B : Type} (a b : A)

def clauses : (cs : CNF B) →
    Run (cs.flatMap (Switch.clause (X := X) a b))
      (80*cs.flatten.length + 32*cs.length + 1)
  | [] => Run.unit []
  | c::cs =>
    (concat (clause a b c) (clauses cs)).visit.change List.flatMap_cons.symm |>.weaken (by
      have len := (Switch.clause_count (X := X) a b c).1
      rw [List.flatten_cons,List.length_append,List.length_cons]
      omega)

def rows : (gs : List (Guard A X B)) →
    Run (gs.flatMap (Switch.row a b)) (200*gs.length + 3*guardSymbols gs + 1)
  | [] => Run.unit []
  | g::gs =>
    (concat (row a b g) (rows gs)).visit.change List.flatMap_cons.symm |>.weaken (by
      have len := (Switch.row_count a b g).1
      simp only [guardSymbols,List.length_cons,List.map_cons,List.sum_cons]
      omega)

def plain : (es : System A X) →
    Run (Switch.plain (B := B) es) (3*symbols es + 4*es.length + 1)
  | [] => Run.unit []
  | (l,r)::es =>
    let head := (lift (B := B) l).both (lift (B := B) r) Prod.mk
    (head.both (plain es) List.cons).weaken (by
      rw [List.length_cons,show symbols ((l,r)::es) = l.length + r.length + symbols es from rfl]
      omega)

def creationCost (w : Nat) := 220*w + 5

/-- Generate the switch, clause and guarded equation templates.
    Concatenation scans only the left operand. -/
def systemRun (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :
    Run (guardSystem a b cs gs es) (creationCost (width cs gs es)) :=
  let switches := concat (clauses a b cs) (rows a b gs)
  (concat switches (plain es)).weaken (by
    have n := (Switch.cnf_count (X := X) a b cs).1
    have m := (Switch.rows_count a b gs).1
    rw [List.length_append]
    unfold creationCost width
    omega)

end JCA.GuardRun
