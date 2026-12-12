import JCA.BitRun.Templates

namespace JCA.BitRun.Emit
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

def lift (cs : Formula (Wire A X)) : Gates A X B := cs.map (rename Node.arith)

theorem lift_append (cs ds : Formula (Wire A X)) :
    lift (B := B) cs ++ lift ds = lift (cs ++ ds) := List.map_append.symm

theorem lift_bits (W : Nat) (f : Nat → Formula (Wire A X)) :
    perBit W (fun i => lift (B := B) (f i)) = lift (perBit W f) := by
  simp [lift,perBit,List.map_flatMap,Function.comp_def]

/-- The relabeling is fused into the construction of each gate. -/
def add (z : A ⊕ X) (t : Expr A X) (i : Nat) : Feed (lift (B := B) (addBit z t i)) 480 :=
  castFeed (stageRun (V := Node A X B) (.arith (atom z i)) (.arith (sumBit t i))
    (.arith (.carry z t i)) (.arith (.prop z t i)) (.arith (.gen z t i)) (.arith (.relay z t i))
    (.arith (.out z t i)) (.arith (.carry z t (i+1)))) (by rw [atom_eq]; rfl)

def circuit (W : Nat) (z : A ⊕ X) (t : Expr A X) :
    Feed (lift (B := B) (adder W z t)) (481*W + 49) :=
  let beginCarry := force (V := Node A X B) (.arith (.carry z t 0)) false
  let stop := force (V := Node A X B) (.arith (.carry z t W)) false
  let middle := castFeed (ys := fun _ => lift (perBit W (addBit z t)))
    (bits _ (add (B := B) z t) W) (lift_bits W (addBit z t))
  weaken (castFeed (append (append beginCarry middle) stop) (by
    rw [adder,← lift_append,← lift_append]; rfl)) (by unfold scanCost; omega)

def word (W : Nat) : (w : Expr A X) →
    Feed (lift (B := B) (emitWord W w)) ((481*W+50)*w.length + 1)
  | [] => nil
  | z :: t =>
    weaken (visit (castFeed (ys := fun _ => lift (emitWord W (z :: t)))
      (append (circuit W z t) (word W t)) (lift_append _ _)))
      (by rw [List.length_cons,Nat.mul_succ]; omega)

def row (W : Nat) (p : Expr A X × Expr A X) :
    Feed (plain (B := B) W p) ((481*W+50)*(p.1.length+p.2.length) + 49*W+3) :=
  let sides := castFeed (ys := fun _ => lift (emitWord W p.1 ++ emitWord W p.2))
    (append (word (B := B) W p.1) (word W p.2)) (lift_append _ _)
  let out := bits (V := Node A X B) _ (fun i => condition (V := Node A X B) (.arith (.fixed true),true)
    (.arith (sumBit p.1 i)) (.arith (sumBit p.2 i))) W
  weaken (append sides out) (by rw [Nat.mul_add (481*W+50)]; unfold scanCost; omega)

def rows (W : Nat) : (es : System A X) →
    Feed (es.flatMap (plain (B := B) W))
      ((481*W+50)*Words.Normalize.symbols es + (49*W+4)*es.length + 1)
  | [] => nil
  | p :: es => weaken (visit (append (row W p) (rows W es))) (by
    rw [show Words.Normalize.symbols (p :: es) =
      p.1.length+p.2.length+Words.Normalize.symbols es from rfl,
      List.length_cons,Nat.mul_add (481*W+50) _ (Words.Normalize.symbols es),Nat.mul_succ (49*W+4)]
    omega)

end JCA.BitRun.Emit
