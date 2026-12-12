import JCA.RationalTransfer.Pins
import JCA.RationalTransfer.Generate

namespace JCA.RationalTransfer
open Binary Binary.Problem RationalTrees RationalReplay

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  [DecidableEq I] (E : R.Index)

def values (b : Bool) (v : Coord H I → Raw) :=
  E.plan.value b ((vars R).subst v)

def view (v : Coord H I → Raw) (x : Coord H I) : T (Coord H I) := lift (v x)

omit [DecidableEq I] in
theorem read_view (v : Coord H I → T (Coord H I)) (old : ∀ x, Old (v x)) :
    ∃ a : Coord H I → Raw, (∀ x, One (a x)) ∧ v = view a := by
  obtain ⟨a,h⟩ := Classical.skolem.mp fun x => (old_iff _).mp (old x)
  exact ⟨a,fun x => (h x).1,funext fun x => (h x).2⟩

theorem ports_view (b : Bool) (v : Coord H I → Raw) :
    ports (pin E b) (view v) = fun s => lift (values E b v s) := by
  funext s
  rw [port_val]
  unfold view
  rw [run_lift,Plan.openValue_sub]
  rfl

theorem values_one (b : Bool) {v : Coord H I → Raw} (one : ∀ x, One (v x)) (s : R.Slot) :
    One (values E b v s) := by
  rw [values, ← Plan.openValue_sub]
  exact one_sub (E.plan.openValue_one b (A := vars R) ⟨fun _ => trivial,fun _ => trivial⟩ s)
    (fun x _ => one x)

omit [DecidableEq I] in
theorem expected_one (b : Bool) (i : I) : One (expected R b i) := by
  simp only [expected]
  split
  · rw [one_cell]
    exact ⟨one_encode (d := (vars R).inputs) (fun _ => trivial) _,trivial⟩
  · trivial

omit [DecidableEq I] in
theorem expected_sub (b : Bool) (v : Coord H I → Raw) (i : I) :
    (expected R b i).sub v =
      if R.group i = b then cell L i (encode L ((vars R).subst v).inputs (R.lhs i))
        (((vars R).subst v).proofAt i false)
      else ((vars R).subst v).proofAt i false := by
  unfold expected
  split
  · rw [cell_sub,encode_sub]; rfl
  · rfl

/-- The new equations on an old valuation are exactly the old row,
    including the shifted lists for the goals in the checked group. -/
theorem observed (b : Bool) {v : Coord H I → Raw} (one : ∀ x, One (v x)) :
    RationalReplay.Row (pin E b) (conclusion E b) (view v) ↔
      Binary.Problem.conclusion b ((vars R).subst v) := by
  rw [row_iff]
  unfold Binary.Problem.conclusion
  apply forall_congr'
  intro i
  rw [← expected_sub]
  unfold view
  rw [run_lift]
  constructor
  · exact fun h => lift_one (one _) (one_sub (expected_one _ _) (fun x _ => one x)) h
  · exact fun h => congrArg (lift (X := Coord H I)) h

end JCA.RationalTransfer
