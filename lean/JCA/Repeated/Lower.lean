import JCA.Repeated.Readback
import JCA.Repeated.Template

/- Round 36. Only the first row's conclusion depends on the input
   configuration. Everything else is fixed by the counter machine. -/
namespace JCA.Repeated.Machine
open History Binary Branching LinearExamples Certificate

variable {Q : Type} [DecidableEq Q] (M : Machine Q) (qs : Cover Q)
  {S : Type} {r : S → Nat}

def source := M.diagram.system (glyphs _) (visible qs) (states _)

def start (initial : Config Q) : Diagram.Goal M.G (Visible Q) M.Check :=
  Diagram.first (showConfig initial)

def goal := M.diagram.second

theorem source_iff (initial : Config Q) :
    (M.source qs).Possible (M.start initial) M.goal ↔ M.Runs initial :=
  (M.diagram.source _ _ _ .last _).trans (M.shift_iff _)

theorem steps_iff (initial : Config Q) :
    (∃ d, (M.source qs).Steps (fill d (M.start initial)) (fill d M.goal)) ↔ M.Runs initial :=
  (Iff.symm (exists_congr (fun _ => Rules.reach_iff))).trans (M.source_iff qs initial)

variable (P : Padding r)

def template := (M.source qs).template P M.start M.goal

theorem reduction (initial : Config Q) :
    (M.template qs P).Asked initial ↔ M.Runs initial :=
  ((M.source qs).template_asked P M.start M.goal initial).trans (M.source_iff qs initial)

theorem shape (initial : Config Q) : (M.template qs P).Shape initial :=
  (M.source qs).template_shape P M.start M.goal initial

theorem split (initial : Config Q) : (M.template qs P).Split initial :=
  (M.source qs).template_split P M.start M.goal initial

theorem top_reduction (initial : Config Q) :
    (M.template qs P).Top initial ↔ M.Runs initial :=
  ((M.source qs).template_top P M.start M.goal initial).trans (M.source_iff qs initial)

theorem two_reduction (initial : Config Q) :
    (M.template qs P).Two initial ↔ M.Runs initial :=
  ((M.source qs).template_two P M.start M.goal initial).trans (M.source_iff qs initial)

include qs P in
/-- A single fixed premise and sample suffice for every initial
    configuration of the given machine. The template above computes
    the witnesses. Only the one-equation conclusion reads the input. -/
theorem fixed :
    ∃ p, ∃ (F : Template (Config Q) r p), ∀ initial,
      (Prefix (U 6 p) F.premise (F.conclusion initial) [F.exampleTree] ↔ M.Runs initial) ∧
      F.Shape initial ∧ F.Split initial :=
  ⟨_,M.template qs P,fun v => ⟨M.reduction qs P v,M.shape qs P v,M.split qs P v⟩⟩

end JCA.Repeated.Machine
