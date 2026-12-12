import JCA.BitRun.Selectors

namespace JCA.BitRun.Emit
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

/-- Count plain symbols by actual list scans. These determine the bit
    width consumed by all loops, even if there are no letters. -/
def measure : (es : System A X) →
    DAG.Run (Words.Normalize.symbols es) (Words.Normalize.symbols es + 5*es.length + 1)
  | [] => Run.unit 0
  | (u,v) :: es =>
    let len := (Front.sizeRun u).both (Front.sizeRun v) Nat.add
    (len.both (measure es) Nat.add).visit.weaken (by
      rw [show Words.Normalize.symbols ((u,v)::es) =
        u.length+v.length+Words.Normalize.symbols es from rfl,List.length_cons]
      omega)

def bitsNeeded (es : System A X) :
    DAG.Run (width (Words.Normalize.symbols es)) (Words.Normalize.symbols es + 5*es.length + 3) :=
  let m := measure es
  ⟨width m.result,m.ticks+2,congrArg width m.correct,Nat.add_le_add_right m.bound 2⟩

def assemble (W : Nat) (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    Gates A X B :=
  pin (.arith (.fixed false)) false ++ pin (.arith (.fixed true)) true ++
    cs.flatMap requireClause ++ es.flatMap (plain W) ++ gs.flatMap (Links.test W)

def buildCost (W L C G n e : Nat) :=
  48 + (97*L + 49*C + 1) + ((481*W+50)*n + (49*W+4)*e + 1) +
    ((49*W+2)*G + 1)

def feed (W : Nat) (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    Feed (assemble W cs gs es)
      (buildCost W cs.flatten.length cs.length gs.length (Words.Normalize.symbols es) es.length) :=
  let start := append (force (V := Node A X B) (.arith (.fixed false)) false)
    (force (V := Node A X B) (.arith (.fixed true)) true)
  let logic := append start (clauses cs)
  weaken (append (append logic (rows W es)) (links W gs)) (by unfold buildCost; omega)

theorem linear (L C G n e : Nat) :
    n + 5*e + 3 + buildCost (width n) L C G n e ≤ 50 * Guarded.count L C n (G+e) := by
  simp only [buildCost,Guarded.count,clauseCount,width,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
    Nat.mul_one,Nat.one_mul]
  omega

theorem assembled (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    assemble (width (Words.Normalize.symbols es)) cs gs es = Links.build cs gs es := by
  simp [assemble,Links.build,Guarded.build,Guarded.total,Words.guardSymbols]

def build (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    DAG.Run (Links.build cs gs es) (50 * Links.cost cs gs es) :=
  let run := (bitsNeeded es).bind
    (n := buildCost (width (Words.Normalize.symbols es)) cs.flatten.length cs.length
      gs.length (Words.Normalize.symbols es) es.length)
    (fun W => assemble W cs gs es) fun W eq =>
      (Front.Stream.finish (feed W cs gs es)).weaken (by rw [eq]; exact Nat.le_refl _)
  (run.change (assembled ..)).weaken (linear ..)

end JCA.BitRun.Emit
