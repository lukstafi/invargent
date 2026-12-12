import JCA.Stacks.Replay
import JCA.Stacks.Reduction

namespace JCA.Stacks.Private
open Replay

/-- Identifying the private states of different edges lets a run
    enter one block and leave another. -/
def forget {Q : Type} {n b : Nat} : State Q n b → Q ⊕ Block.Phase b
  | .main q => .inl q
  | .inside _ p => .inr p

def c := Codec.indexed 1
def branch : List (Edge Bool (Fin 1)) :=
  [⟨false,false,false,.stay⟩,⟨false,true,false,.empty⟩]

def start : Config Bool (Fin 1) := ⟨false,[0],[]⟩
def wrong : Config Bool (Fin 1) := ⟨true,[0],[]⟩

abbrev good := compile c branch
abbrev bad := good.map (Orient.rename false forget)
abbrev registers := encode c branch
abbrev shared (x : Config Bool (Fin 1)) := Orient.place false forget (registers x)

/-- Entry of the self-loop followed by exit of the empty test. -/
theorem leaks : replay bad (shared start) [0,3] = some (shared wrong) := by decide +kernel

theorem rejects : replay good (registers start) [0,3] = none := by decide +kernel

private theorem only {x y} (r : Run branch x y) (h : x = start) : y = start := by
  induction r with
  | refl => exact h
  | cons s _ ih =>
    apply ih
    obtain ⟨e,m,xs,ys,t,rfl,rfl,act⟩ := s
    simp [branch] at m
    rcases m with rfl | rfl <;> simp [Op.Step,atSide,start] at act h ⊢
    · simpa [act] using h
    · simp [h] at act

theorem impossible : ¬Run branch start wrong := by
  intro r
  have h := only r rfl
  simp [wrong,start] at h

theorem counterexample :
    Counter.Run bad (shared start) (shared wrong) ∧
    ¬Counter.Run good (registers start) (registers wrong) :=
  ⟨(sound bad leaks).counter_run,fun p => impossible ((reduction c branch start wrong).mp p)⟩

end JCA.Stacks.Private
