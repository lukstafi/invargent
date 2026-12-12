import JCA.FixedSamples.SynthesisRun

namespace JCA.FixedSamples.Meter

private theorem trace_degree {l x n a b : Nat} (hx : Degree l 1 x a)
    (hn : Degree l 1 n b) (p k q : Nat) :
    Degree l 5 (traceCost x n p k q) (traceCost a b p k q) :=
  let lookup := ((Degree.fixed l 1 k).add (hx.scan (Degree.fixed l 0 3))).add (Degree.fixed ..)
  let decision := Degree.decision_degree p q lookup hx hn
  let palette := (Degree.fixed l 0 p).scan (decision.add (Degree.fixed ..))
  hx.scan (palette.add (Degree.fixed ..))

theorem build_degree (x d c q m : Nat) :
    buildCost x d c q m ≤ buildCost 1 1 1 q m * (x+d+c+1)^5 := by
  let l := x+d+c
  have vars := Degree.coordinate (show x ≤ l by unfold l; omega)
  have pre := Degree.coordinate (show d ≤ l by unfold l; omega)
  have post := Degree.coordinate (show c ≤ l by unfold l; omega)
  have names : Degree l 1 (pointsCost x q) (pointsCost 1 q) :=
    ((vars.scan (Degree.fixed l 0 1)).add (Degree.fixed ..)).add vars
  have start := ((names.add (Degree.fixed l 1 (paletteCost q m))).add
    (pre.scan (Degree.fixed l 0 3))).add (post.scan (Degree.fixed l 0 3))
  have points := vars.add (Degree.fixed l 1 q)
  have recover := trace_degree points (pre.add post) (q^(m+1)) (readCost m) q
  have write : Degree l 1 (writeCost (x+q) m) (writeCost (1+q) m) :=
    (((points.scan (Degree.fixed l 0 1)).add (Degree.fixed ..)).add
      (Degree.fixed ..)).add (Degree.fixed ..)
  exact ((start.raise (by decide : 1 ≤ 5)).add recover).add
    ((vars.scan write).raise (by decide))

theorem quintic (x d c q m : Nat) :
    synthesisCost x d c q m ≤ synthesisCost 1 1 1 q m * (x+d+c+1)^5 := by
  have check : Degree (x+d+c) 4 (guardBudget x d c q m) (guardBudget 1 1 1 q m) :=
    guard_quartic ..
  have out : Degree (x+d+c) 5 (buildCost x d c q m) (buildCost 1 1 1 q m) :=
    build_degree ..
  exact ((check.raise (by decide : 4 ≤ 5)).add (Degree.fixed ..)).add out

end JCA.FixedSamples.Meter

namespace JCA.FixedSamples
open Programs LinearExamples

variable {S X B : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X] [DecidableEq B]
    (only : ∀ s, rank s = 0) (base : Tree rank)
    (ss : Roster S) (xs : Roster X) (D C : Constraint rank X) (es : Samples rank X B)

/-- A fifth-power budget covers testing the input, deciding existence,
    recovering all columns and writing the answer equations. -/
theorem synthesis_bound :
    (run only base ss xs D C es).1 = synthesize only base ss xs D C es ∧
      (run only base ss xs D C es).2 ≤ Meter.synthesisCost 1 1 1 ss.items.length es.length *
        (xs.items.length + D.length + C.length + 1)^5 :=
  ⟨(Meter.synthesisRun only base ss xs D C es).correct,
    Nat.le_trans (Meter.synthesisRun only base ss xs D C es).bound (Meter.quintic ..)⟩

theorem run_iff :
    (∃ E, (run only base ss xs D C es).1 = .success E) ↔
      Independent xs.items es ∧ Plain D C es := by
  rw [(synthesis_bound ..).1,synthesize_iff]

theorem run_sound {E} (yes : (run only base ss xs D C es).1 = .success E) :
    Independent xs.items es ∧ Ordinary D C (projects E) ∧
      LinearExamples.Covers es (projects E) ∧ E.length = xs.items.length := by
  rw [(synthesis_bound ..).1] at yes
  have spec := synthesize_spec only base ss xs D C es
  rwa [yes] at spec

end JCA.FixedSamples
