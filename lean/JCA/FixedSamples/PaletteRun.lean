import JCA.FixedSamples.Work

namespace JCA.FixedSamples.Meter
open DAG Programs

variable {S A B C : Type}

def cartesianCost (x y : Nat) := scanCost x (scanCost y 1 + y)

def cartesian (xs : List A) (ys : List B) (f : A → B → C) :
    DAG.Run (xs.flatMap fun x => ys.map (f x)) (cartesianCost xs.length ys.length) :=
  flatten _ xs (fun x _ => map (f x) ys (fun _ _ => DAG.Run.unit _))
    (fun _ _ => Nat.le_of_eq (List.length_map _))

def vectorCost (q : Nat) : Nat → Nat
  | 0 => 1
  | m+1 => vectorCost q m + cartesianCost q (q^m)

def vectors (ss : Roster S) :
    (m : Nat) → DAG.Run (tuples (space ss) m).list (vectorCost ss.items.length m)
  | 0 => DAG.Run.unit [Fin.elim0]
  | m+1 =>
    let prev := vectors ss m
    let step := cartesian ss.items prev.result
      (fun x f => Fin.cases (motive := fun _ => S) x f)
    ⟨step.result,prev.ticks + step.ticks,
      by rw [step.correct,prev.correct]; rfl,
      by
        have len : prev.result.length = ss.items.length^m :=
          (congrArg List.length prev.correct).trans (tuple_size _ _)
        exact Nat.add_le_add prev.bound (by simpa only [len] using step.bound)⟩

def paletteCost (q m : Nat) := vectorCost q m + cartesianCost q (q^m)

private theorem space_eq {x y : Space A} (h : x.list = y.list) : x = y := by
  cases x; cases y; congr

def paletteRun (ss : Roster S) (m : Nat) :
    DAG.Run (palette ss m) (paletteCost ss.items.length m) :=
  let prev := vectors ss m
  let step := cartesian ss.items prev.result Prod.mk
  have eq : step.result = (palette ss m).list := by rw [step.correct,prev.correct]; rfl
  let result : Space (Column S m) :=
    ⟨step.result,fun x => eq.symm ▸ (palette ss m).complete x⟩
  ⟨result,prev.ticks+step.ticks,
    space_eq eq,
    by
      have len : prev.result.length = ss.items.length^m :=
        (congrArg List.length prev.correct).trans (tuple_size _ _)
      exact Nat.add_le_add prev.bound (by simpa only [len] using step.bound)⟩

end JCA.FixedSamples.Meter
