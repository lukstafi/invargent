import JCA.Stacks.Replay
import JCA.Stacks.Reduction

namespace JCA.Stacks.Scratch
open Replay

/-- A faulty version omits just the two tests on C at command
    boundaries. The internal tests are unchanged. -/
def unchecked {Q : Type} {n b : Nat} (e : Counter.Edge (State Q n b)) :=
  match e.src, e.tgt with
  | .main _, _ | _, .main _ => {e with c := .stay}
  | _, _ => e

def c := Codec.indexed 1
def moveTop : List (Edge (Fin 3) (Fin 1)) :=
  [⟨0,1,false,.pop 0⟩,⟨1,2,true,.push 0⟩]

def start : Config (Fin 3) (Fin 1) := ⟨0,[0,0],[]⟩
def done : Config (Fin 3) (Fin 1) := ⟨2,[0],[0]⟩
def wrong : Config (Fin 3) (Fin 1) := ⟨2,[],[0,0]⟩

abbrev registers := encode c moveTop
abbrev good := compile c moveTop
abbrev bad := good.map unchecked

def honest : List Nat := [0,9,6,5,7,8,4,3,2,1,11,14,17,20,12]
def early : List Nat := [0,9,6,5,7,8,4,3,1,11,14,15,19,18,16,17,20,12]

/-- The 15-instruction trace transfers exactly the top letter. -/
theorem accepts : replay good (registers start) honest = some (registers done) := by
  decide +kernel

/-- Skipping instruction 2 leaves one unit on C after the pop.
    The next push counts it toward the other stack. -/
theorem leaks : replay bad (registers start) early = some (registers wrong) := by
  decide +kernel

theorem rejects : replay good (registers start) early = none := by decide +kernel

theorem actual : Run moveTop start done :=
  (reduction c moveTop start done).mp (sound good accepts).counter_run

private def Legal (x : Config (Fin 3) (Fin 1)) :=
  if x.state = 0 then x.left = [0,0] else x.left = [0]

private theorem preserved {x y} (r : Run moveTop x y) (h : Legal x) : Legal y := by
  induction r with
  | refl => exact h
  | cons s _ ih =>
    apply ih
    obtain ⟨e,m,xs,ys,t,rfl,rfl,act⟩ := s
    simp [moveTop] at m
    rcases m with rfl | rfl <;> simp [Op.Step,Legal,atSide] at act h ⊢
    · simp [act] at h
      exact h
    · exact h

theorem impossible : ¬Run moveTop start wrong := by
  intro r
  have h := preserved r (by simp [Legal,start])
  simp [Legal,wrong] at h

theorem counterexample :
    Counter.Run bad (registers start) (registers wrong) ∧
    ¬Counter.Run good (registers start) (registers wrong) :=
  ⟨(sound bad leaks).counter_run,fun p => impossible ((reduction c moveTop start wrong).mp p)⟩

end JCA.Stacks.Scratch
