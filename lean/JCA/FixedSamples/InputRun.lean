import JCA.FixedSamples.DecideRun
import JCA.FixedSamples.PaletteRun

namespace JCA.FixedSamples.Meter
open DAG Programs LinearExamples

variable {S X B : Type} {rank : S → Nat}

def linksRun (D : Constraint rank X) : DAG.Run (links D) (scanCost D.length 3) :=
  map (fun e : Eqn rank X => (point e.lhs,point e.rhs)) D
    (fun _ _ => (DAG.Run.unit _).visit.visit)

def pointsCost (x q : Nat) := scanCost x 1 + scanCost q 1 + x

private theorem roster_eq {x y : Roster X} (h : x.items = y.items) : x = y := by
  cases x; cases y; congr

def pointsRun (xs : Roster X) (ss : Roster S) :
    DAG.Run (points xs ss) (pointsCost xs.items.length ss.items.length) :=
  let vars := map (Sum.inl (β := S)) xs.items (fun _ _ => DAG.Run.unit _)
  let syms := map (Sum.inr (α := X)) ss.items (fun _ _ => DAG.Run.unit _)
  have eq : vars.result ++ syms.result = (points xs ss).items := by
    rw [vars.correct,syms.correct]; rfl
  let result : Roster (Point X S) :=
    ⟨_,eq.symm ▸ (points xs ss).complete,eq.symm ▸ (points xs ss).unique⟩
  ⟨result,vars.ticks + syms.ticks + xs.items.length,roster_eq eq,
    Nat.add_le_add_right (Nat.add_le_add vars.bound syms.bound) _⟩

variable [DecidableEq S]

def readCost (m : Nat) := m + scanCost m (m+2) + 2

/-- Accessing sample i in the input list costs i+1 visits. Reading a
    coordinate from the sample and testing its leaf costs one more. -/
def allowedRun (es : Samples rank X B) (x : Point X S) (v : Column S es.length) :
    DAG.Run (allowed es x v) (readCost es.length) :=
  match x with
  | .inl a =>
    let read := fun i : Fin es.length =>
      show DAG.Run (accepts (es.get i a) (high i v)) (es.length+2) from
        ⟨_,i.val+2,rfl,by omega⟩
    let scan := DAG.Run.all (p := fun i => accepts (es.get i a) (high i v))
      read (Colouring.indices es.length)
    ⟨scan.result,es.length+scan.ticks+2,scan.correct,
      Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _)
        (Nat.le_trans scan.bound (scan_mono (by simp) (Nat.le_refl _)))) _⟩
  | .inr a =>
    let scan := DAG.Run.all (p := fun i => decide (high i v = low v))
      (fun _ => DAG.Run.unit _) (Colouring.indices es.length)
    ⟨scan.result && decide (low v = a),es.length+scan.ticks+2,
      by rw [scan.correct]; rfl,
      Nat.add_le_add_right (Nat.add_le_add (Nat.le_refl _)
        (Nat.le_trans scan.bound (scan_mono (by simp) (by omega)))) _⟩

end JCA.FixedSamples.Meter
