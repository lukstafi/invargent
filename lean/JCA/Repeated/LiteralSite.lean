import JCA.Repeated.Single
import JCA.Repeated.Languages

namespace JCA.Repeated
open Branching Binary Stacks

variable {S : Type} {r : S → Nat} (P : Padding r)

namespace Universal

def block := Indexed.ground P Interpreter.E.diagram
  (glyphs Interpreter.controls Interpreter.symbols)
  (letters Interpreter.controls Interpreter.symbols)
  (states Interpreter.controls Interpreter.symbols) start

/-- One ground subterm at a fixed position determines the input program
    and configuration. Its node count is linear in their unary length. -/
theorem single :
    ∃ G : Single Instance P, G.word = block P ∧ G.Correct length accepts ∧ Lower G.asks := by
  obtain ⟨G,word,ok⟩ := Indexed.blank P length accepts Interpreter.E.diagram
    (glyphs Interpreter.controls Interpreter.symbols)
    (letters Interpreter.controls Interpreter.symbols)
    (states Interpreter.controls Interpreter.symbols) start (reduction P) (linear P)
    input_inj empty rfl
  exact ⟨G,word,ok,diagonal (fun x => (ok.2.2.2.2 x).1)⟩

end Universal

namespace TapeMachine

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
  (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A)

def block := Indexed.ground P (engine M).diagram (moves qs as) (views qs as) (checks qs as) (start M)

theorem single :
    ∃ G : Single (List A) P, G.word = block P M qs as ∧ G.Correct List.length M.Halts :=
  Indexed.blank P List.length M.Halts (engine M).diagram
    (moves qs as) (views qs as) (checks qs as) (start M) (quantified_iff M qs as P)
    (linear M qs as P) (fun _ _ e => congrArg (fun x => x.v.r) (visible_inj e)) [] rfl

/-- The prefix version has one fixed equation per side and a
    single input position in the conclusion, for every Turing domain. -/
theorem site {L : List Bool → Prop} (t : Turing.Diagonal.Program) (h : t.Language L) :
    ∃ F : Single (List Bool) P, F.word = block P t.machine t.statesCover t.alphabet ∘ t.word ∧
      F.Correct List.length L := by
  obtain ⟨G,code,inj,⟨b,k,bounds⟩,count,others,ok⟩ := single P t.machine t.statesCover t.alphabet
  let F : Single (List Bool) P :=
    ⟨G.p,G.premise,G.inputs,G.site,fun w => G.word (t.word w)⟩
  have word : F.word = block P t.machine t.statesCover t.alphabet ∘ t.word :=
    congrArg (fun f => f ∘ t.word) code
  refine ⟨F,word,fun v w e => word_inj t v w (inj _ _ e),⟨b,k,?_⟩,count,others,?_⟩
  · intro w
    have size := bounds (t.word w)
    rw [show (t.word w).length = w.length from List.length_map _] at size
    exact size
  · intro w
    exact ⟨(ok (t.word w)).1.trans (h w),(ok (t.word w)).2⟩

end TapeMachine
end JCA.Repeated
