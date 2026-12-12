import JCA.Colouring.Untagged
import JCA.Colouring.Earlier

namespace JCA.Colouring.Controls
variable {S : Type} {rank : S → Nat} (K : Kit rank)

def triangle : Graph 3 6 := ⟨fun i => (arc i).1,fun i => (arc i).2⟩

def endpoints : Fin 6 → Fin 4 × Fin 4
  | 0 => (0,1)
  | 1 => (0,2)
  | 2 => (0,3)
  | 3 => (1,2)
  | 4 => (1,3)
  | 5 => (2,3)

def clique : Graph 4 6 := ⟨fun i => (endpoints i).1,fun i => (endpoints i).2⟩

theorem four : ¬ clique.Colourable := by
  rintro ⟨c,proper⟩
  have a : c 0 ≠ c 1 := proper 0
  have b : c 0 ≠ c 2 := proper 1
  have d : c 0 ≠ c 3 := proper 2
  have e : c 1 ≠ c 2 := proper 3
  have f : c 1 ≠ c 3 := proper 4
  have g : c 2 ≠ c 3 := proper 5
  omega

theorem accepted :
    Pins.Answer K triangle ∧ Six.Answer false K triangle ∧ Six.Answer true K triangle := by
  have col : triangle.Colourable := ⟨id,arc_diff⟩
  exact ⟨Pins.complete K _ col,Six.complete false K _ col,Six.complete true K _ col⟩

theorem rejected :
    ¬ Pins.Answer K clique ∧ ¬ Six.Answer false K clique ∧ ¬ Six.Answer true K clique := by
  rw [Pins.reduction,Six.reduction,Six.reduction]
  exact ⟨four,four,four⟩

theorem false_positives :
    Pins.Untagged.Answer K clique ∧ Six.Earlier.Answer K clique :=
  ⟨Pins.Untagged.universal K _,Six.Earlier.universal K _⟩

/-- More than one ground constant and no binary symbol. -/
def arity (i : Fin 4) : Nat := if i = 1 then 3 else if i = 2 then 1 else 0
def ternary : Kit arity := ⟨0,rfl,1,by decide⟩

example : Pins.Answer ternary triangle := (accepted _).1
example : ¬ Six.Answer false ternary clique := (rejected _).2.1
example : Pins.Untagged.Answer ternary clique := (false_positives _).1

end JCA.Colouring.Controls
