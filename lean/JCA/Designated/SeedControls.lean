import JCA.Designated.Extension
import JCA.Designated.Controls

namespace JCA.Designated.Seed.Example
open Pattern Certificate Controls

def packing : Packing rank :=
  .unary (by intro b; cases b <;> decide) ⟨false,rfl⟩

abbrev u : Mask 1 := fun _ => True
abbrev none : Mask 1 := fun _ => False
abbrev no : Comparison 1 := fun _ _ => False
abbrev skip : Unit → System rank 1 := fun _ => []

def Q : Maximal.Tuple rank 1 Unit := fun _ => node true (fun _ => hole ())

/-- The projected family of all nonempty unary words cannot be
    presented without a visible private input. Its witness needs
    permission to read that input. -/
example : Admits u u (reflexive u) u .both skip skip no u (inst Q) := by
  rw [← present_iff _ _ _ _ _ _ _ _ _ [()] base Q packing sig (fun _ => .head _)]
  decide

example : ¬ Admits u u (reflexive u) u .both skip skip no none (inst Q) := by
  rw [← present_iff _ _ _ _ _ _ _ _ _ [()] base Q packing sig (fun _ => .head _)]
  decide

example : (maximize u u (reflexive u) u .both skip skip no u [()] base Q packing).map
    List.length = [1] := by decide

example : (maximize u u (reflexive u) u .both skip skip no u [()] base Q packing).all
    (fun E => (Maximal.witnesses base E ([] : Matrix rank 1 Empty)).isSome) := by decide

abbrev both : Mask 2 := fun _ => True
abbrev key : Mask 2 := fun i => i = 1
abbrev see : Comparison 2 := fun _ i => i = 0
abbrev denied : Mask 2 := fun _ => False

def point (i : Fin 2) (b : Bool) : System rank 2 :=
  [⟨hole i,lift (if b then Tree.node true (fun _ => base) else base)⟩]

def seed : Matrix rank 2 Empty := [⟨hole (.inl 1),hole (.inl 0)⟩]

def results := extend both key (reflexive both) key .both (point 0) (point 1)
  see denied [false,true] base packing seed

set_option maxRecDepth 6000 in
/-- The two branches have incompatible premises. The equation y=x
    activates each one and is already maximal. -/
example : results.map (fun r => r.2.map List.length) = some [1] := by decide

end JCA.Designated.Seed.Example
