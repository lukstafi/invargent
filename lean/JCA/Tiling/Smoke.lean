import JCA.Tiling.Examples

/- Also runnable with lake env lean JCA/Tiling/Smoke.lean.
   The `#guard` lines execute `Torus.run` and inspect the emitted equation
   lists. The theorems below are specification controls on `Domino.Tiled`,
   transferred through `Torus.run_iff`. -/
namespace JCA.Tiling.Torus.Examples

local instance : DecidableRel blocked.horizontal := by unfold blocked; infer_instance
local instance : DecidableRel blocked.vertical := by unfold blocked; infer_instance
local instance : DecidableRel freeTiles.horizontal := by unfold freeTiles; infer_instance
local instance : DecidableRel freeTiles.vertical := by unfold freeTiles; infer_instance

def stats (n : Nat) {m : Nat} {B : Type} (D : Domino B m) (cover : Binary.Cover B)
    [DecidableEq B] [DecidableRel D.horizontal] [DecidableRel D.vertical] :
    Nat × Nat × Nat × Nat × Nat :=
  let J := run n D cover
  (J.size, (J.D false).length, (J.C false).length, (J.D true).length, (J.C true).length)

def hasVarEq {d : Nat} (Q : Constraint Binary.Signature.arity (Fin d))
    (lhs rhs : Fin d) : Bool :=
  Q.any fun e =>
    match e.lhs, e.rhs with
    | .hole x, .hole y => x == lhs && y == rhs
    | _, _ => false

#guard stats 0 blocked tiles == (188, 148, 40, 148, 46)
#guard stats 1 blocked tiles == (762, 626, 136, 626, 157)
#guard stats 2 blocked tiles == (1692, 1444, 248, 1444, 288)

theorem run_positive (n : Nat) :
    let J := run n freeTiles tiles
    HasPrefixAnswer J.U J.D J.C :=
  (run_iff n freeTiles tiles).mpr
    ⟨fun _ _ => false, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, fun _ => rfl⟩

/-- Horizontal-adjacency control at every width, including the one-cell
    self-edge at `n = 0`. -/
theorem run_blocked (n : Nat) :
    let J := run n blocked tiles
    ¬ HasPrefixAnswer J.U J.D J.C :=
  fun h => impossible n ((run_iff n blocked tiles).mp h)

/-- Vertical-adjacency control: horizontal edges and the initial pin hold,
    while no two consecutive vertical steps are legal. -/
def verticalBlocked : Domino Bool 1 where
  horizontal _ _ := True
  vertical x y := x = false ∧ y = true
  word _ := false

local instance : DecidableRel verticalBlocked.horizontal := by
  unfold verticalBlocked; infer_instance
local instance : DecidableRel verticalBlocked.vertical := by
  unfold verticalBlocked; infer_instance

theorem run_verticalBlocked (n : Nat) :
    let J := run n verticalBlocked tiles
    ¬ HasPrefixAnswer J.U J.D J.C := by
  intro J h
  obtain ⟨G, ok⟩ := (run_iff n verticalBlocked tiles).mp h
  let z := address n 0
  have hz := address_length n 0
  have first := (ok.vertical z z hz hz).2
  have next := (ok.vertical z (inc z) hz (by simp [z])).1
  exact Bool.noConfusion (first.symm.trans next)

/-- Width-1 fixture where the forward edge `(false, true)` is legal and the
    wraparound edge `(true, false)` is forbidden. Flipping the second pinned
    letter from `false` to `true` turns a tilable instance into an untilable one. -/
def wrapWord (b : Bool) : Domino Bool 2 where
  horizontal x y := x = false ∨ y = true
  vertical _ _ := True
  word i := if i.val = 0 then false else b

local instance (b : Bool) : DecidableRel (wrapWord b).horizontal := by
  unfold wrapWord; infer_instance
local instance (b : Bool) : DecidableRel (wrapWord b).vertical := by
  unfold wrapWord; infer_instance

theorem run_wrapWord_false :
    let J := run 1 (wrapWord false) tiles
    HasPrefixAnswer J.U J.D J.C :=
  (run_iff 1 (wrapWord false) tiles).mpr
    ⟨fun _ _ => false, fun _ _ _ _ => Or.inl rfl, fun _ _ _ _ => trivial,
     fun i => by cases i with | mk v lt => cases v <;> rfl⟩

theorem run_wrapWord_true :
    let J := run 1 (wrapWord true) tiles
    ¬ HasPrefixAnswer J.U J.D J.C := by
  intro J h
  obtain ⟨G, ok⟩ := (run_iff 1 (wrapWord true) tiles).mp h
  have pin0 : G [false] [false] = false := ok.initial ⟨0, by decide⟩
  have pin1 : G [true] [false] = true := ok.initial ⟨1, by decide⟩
  have wrap : (wrapWord true).horizontal (G [true] [false]) (G (inc [true]) [false]) :=
    ok.horizontal [true] [false] rfl rfl
  simp only [wrapWord, inc, pin0, pin1] at wrap
  cases wrap with
  | inl e => exact Bool.noConfusion e
  | inr e => exact Bool.noConfusion e

/- Variable and equation counts do not distinguish the two initial words;
   the pin guards below inspect the emitted equation in `J.C true`. -/
#guard stats 1 (wrapWord false) tiles == stats 1 (wrapWord true) tiles

def hasPin (b c row : Bool) : Bool :=
  let J := run 1 (wrapWord b) tiles
  hasVarEq (J.C row)
    (J.check (.target (final (.letter ⟨1, by decide⟩))) false)
    (J.input (.raw (.target 0 c)))

#guard hasPin false false true == true
#guard hasPin false true true == false
#guard hasPin false false false == false
#guard hasPin true true true == true
#guard hasPin true false true == false
#guard hasPin true true false == false

/-- Compiler-side check that vertical carry-class cuts start at the rotated
    board `Fin.last n` in `J.C true`, not at board `0` or in `J.C false`. -/
def hasVerticalStart (c : Carry 1) (b row : Bool) : Bool :=
  let J := run 1 verticalBlocked tiles
  hasVarEq (J.C row)
    (J.check (.target (.cut (.edge true c b) 0)) false)
    (J.check (.target (.board (Fin.last 1))) false)

#guard hasVerticalStart .stop false true == true
#guard hasVerticalStart .stop true true == true
#guard hasVerticalStart (.more .wrap) false true == true
#guard hasVerticalStart (.more .wrap) true true == true
#guard hasVerticalStart (.more .wrap) false false == false
#guard
  let J := run 1 verticalBlocked tiles
  hasVarEq (J.C true)
    (J.check (.target (.cut (.edge true (.more .wrap) false) 0)) false)
    (J.check (.target (.board 0)) false) == false

end JCA.Tiling.Torus.Examples
