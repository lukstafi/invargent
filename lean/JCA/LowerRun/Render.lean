import JCA.LowerRun.Semantic

namespace JCA.LowerRun
open Words
variable {S X A : Type} {rank : S → Nat} {n : Nat}

namespace Meter

/-- Prepend all control rows in one pass. Each step tests the list
    and constructs five row tags and five list cells. -/
def controlRows (tail : List (Row A X)) :
    (xs : List X) → DAG.Run (xs.flatMap controls ++ tail) (11 * xs.length + 1)
  | [] => DAG.Run.unit tail
  | x :: xs =>
    let t := controlRows tail xs
    ⟨.grow x false :: .pin x false :: .grow x true :: .pin x true :: .sync x :: t.result,
      t.ticks + 11,by rw [t.correct]; rfl,by have := t.bound; rw [List.length_cons]; omega⟩

def code (xs : List X) (gs : List (Gate A X)) :
    DAG.Run (rows xs gs) (11 * xs.length + 3 * gs.length + 6) :=
  let tests := map (f := Row.test) (fun _ => DAG.Run.unit _) gs
  let ctrl := controlRows tests.result xs
  ⟨.split false :: .split true :: ctrl.result,tests.ticks + ctrl.ticks + 4,
    by rw [ctrl.correct,tests.correct]; rfl,
    by have := tests.bound; have := ctrl.bound; omega⟩

/-- Fixed template charges. A template branches on two tags at most,
    emits up to four indexed holes, allocates at most five term nodes,
    two equations, four list cells and one pair. Index construction
    uses the tag, a bit, multiplication by four and a fixed offset.
    The 64 ticks also allow for projections, constants and closures. -/
def template (s : Signature rank) (r : Row (Letter rank) (Fin n)) :
    DAG.Run (draw s r) 64 := ⟨draw s r,64,rfl,Nat.le_refl _⟩

end Meter

def batch (n : Nat) (gs : List (Gate A (Fin n))) : Batch A (Fin n) :=
  ⟨indices n,covered,gs⟩

def tableCost (n k : Nat) :=
  let h := 2 + 5*n + k
  (3*n+1) + (11*n + 3*k + 6) + (66*h+1) + Instance.cost (width n) h + 2

def render (s : Signature rank) (n : Nat) (gs : List (Gate (Letter rank) (Fin n))) :
    DAG.Run (materialize s (batch n gs)) (tableCost n gs.length) :=
  let xs := Meter.range n
  let rs := Meter.code xs.result gs
  let ps := Meter.map (Meter.template s) rs.result
  let out := Instance.pack (width n) ps.result
  ⟨out.result,xs.ticks + rs.ticks + ps.ticks + out.ticks + 2,
    by rw [out.correct,ps.correct,rs.correct,xs.correct]; rfl,
    by
      have := xs.bound
      have := rs.bound
      have := ps.bound
      have := out.bound
      have l : xs.result.length = n := by rw [xs.correct,indices_length]
      have k : rs.result.length = 2 + 5*n + gs.length := by rw [rs.correct,row_count,l]
      have h : ps.result.length = rs.result.length := by rw [ps.correct,List.length_map]
      unfold tableCost
      simp only [Instance.cost] at *
      omega⟩

end JCA.LowerRun
