import JCA.Repeated.Stream

namespace JCA.Repeated
open Branching LinearExamples

variable {S A : Type} {r : S → Nat} (P : Padding r)

namespace Writer

def bits (W : Writer A r) (f : Bool → A) : Writer Bool r :=
  ⟨W.initial,W.extend ∘ f,W.finish⟩

theorem build_bits (W : Writer A r) (f : Bool → A) (w : List Bool) :
    (W.bits f).build P w = W.build P (w.map f) := by
  simp only [build,bits,fold,List.foldl_map]
  rfl

theorem positive (W : Writer A r) {G : Single (List A) P} {L}
    (h : G.Correct List.length L) (eq : G.word = W.build P) (a : A) :
    0 < (W.extend a).cost P := by
  obtain ⟨b,k,cost⟩ := h.2.1
  have zero := (cost []).2
  have one := (cost [a]).1
  rw [eq,List.length_nil,Nat.zero_mul] at zero
  rw [eq,List.length_cons,List.length_nil,W.nodes P,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil] at one
  omega

end Writer

namespace TapeMachine

/-- The varying subtree is made with two fixed contexts, one for
    each bit. Costs count new output nodes with no copying of the
    previous tree. The premise, prefix and sample stay fixed. -/
theorem online {L : List Bool → Prop} (t : Turing.Diagonal.Program) (h : t.Language L) :
    ∃ G : Single (List Bool) P, ∃ W : Writer Bool r,
      G.Correct List.length L ∧ G.word = W.build P ∧
      (∀ a, 0 < (W.extend a).cost P) ∧
      ∀ w, (G.word w).nodes = (G.word []).nodes + (w.map fun a => (W.extend a).cost P).sum := by
  obtain ⟨G,word,ok⟩ := site P t h
  obtain ⟨W,out⟩ := stream P t.machine t.statesCover t.alphabet
  let Z := W.bits (Turing.Diagonal.letter t.extra)
  have eq : G.word = Z.build P := by
    funext w
    rw [word,Function.comp_apply,← out]
    exact (W.build_bits P _ w).symm
  refine ⟨G,Z,ok,eq,Z.positive P ok eq,fun w => ?_⟩
  rw [eq,Z.nodes P w]

end TapeMachine
end JCA.Repeated
