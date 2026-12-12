import JCA.FixedSamples.TraceRun
import JCA.FixedSamples.InputRun
import JCA.FixedSamples.Synthesis

namespace JCA.FixedSamples.Meter
open DAG Programs

variable {A V S : Type} [DecidableEq A] [DecidableEq V] [DecidableEq S]
    {m k n : Nat}

def restrictedCost (l k : Nat) := k + scanCost l 3 + 1

def restrictRun (ok : A → V → Bool) (read : ∀ x v, DAG.Run (ok x v) k)
    (r : Trace A V) (le : r.length ≤ n) (x : A) (v : V) :
    DAG.Run (restrict ok r x v) (restrictedCost n k) :=
  let keepRun := DAG.Run.all (p := keep x v)
    (fun _ => (DAG.Run.unit _).visit.visit) r
  (read x v).conj (keepRun.weaken (scan_mono le (Nat.le_refl _)))

attribute [local instance] tupleEq

def traceCost (l n p k q : Nat) :=
  fillCost l p (decisionCost l n p (restrictedCost l k) q)

def traceRun (xs : Roster A) (ss : Roster S) (vs : Space (Column S m))
    (D C : Links A) (ok : A → Column S m → Bool) (read : ∀ x v, DAG.Run (ok x v) k)
    (a : S) : DAG.Run (fill vs (diagonal a) (ask xs ss vs D C ok) xs.items [])
      (traceCost xs.items.length (D.length+C.length) vs.list.length k ss.items.length) :=
  let query := fun r (h : r.length ≤ xs.items.length) =>
    decideRun xs ss vs D C (restrict ok r) (restrictRun ok read r h)
  fillRun vs _ _ query xs.items [] (Nat.le_refl _)

variable {X : Type} {rank : S → Nat}

def writeCost (l m : Nat) := probeCost l + 1 + (m + scanCost m 1) + 2

def writeRun (only : ∀ s, rank s = 0) (r : Trace (Point X S) (Column S m))
    [DecidableEq X] (le : r.length ≤ n) (a : S) (x : X) :
    DAG.Run (Eqn.mk (.hole (.inl x : X ⊕ Column S m)) ((body only (lookup (diagonal a) r (.inl x))).sub
      (fun v => Pattern.hole (.inr v)))) (writeCost n m) :=
  let v := lookupRun (diagonal a) r (.inl x) le
  let test := DAG.Run.all (p := fun i => decide (high i v.result = low v.result))
    (fun _ => DAG.Run.unit _) (Colouring.indices m)
  let term := if test.result then Pattern.lift (Constants.atom (low v.result) (only _))
    else Pattern.hole v.result
  ⟨⟨.hole (.inl x),term.sub (fun v => .hole (.inr v))⟩,
    v.ticks + (m + test.ticks) + 2,by simp only [term,test.correct,v.correct,body,flat],
    Nat.add_le_add_right (Nat.add_le_add v.bound (Nat.add_le_add (Nat.le_refl _)
      (Nat.le_trans test.bound (scan_mono (by simp) (Nat.le_refl _))))) _⟩

end JCA.FixedSamples.Meter
