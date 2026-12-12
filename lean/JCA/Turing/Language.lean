import JCA.Turing.Diagonal
import JCA.Turing.Decode

namespace JCA.Turing.Diagonal

/-- Recognition or decision on *all* binary words. -/
def Program.Language (r : Program) (L : List Bool → Prop) :=
  ∀ w, r.Accepts w ↔ L w

def Decider.Solves (d : Decider) (L : List Bool → Prop) :=
  ∀ w, d.program.Accepts w ∧ (d.Reports w true ↔ L w)

variable {I : Type u} (make : Program → I) (yes : I → Prop)

/-- Partial preprocessing rejects malformed inputs before forming an
    instance. Its domain consists exactly of the canonical encodings. -/
def preprocess (bits : List Bool) : Option I := (decode bits).map make

def question (bits : List Bool) := ∃ i, preprocess make bits = some i ∧ yes i

theorem preprocess_ok (p : Program) : preprocess make p.encode = some (make p) := by
  simp [preprocess,decode_encode]

theorem question_ok (p : Program) : question make yes p.encode ↔ yes (make p) := by
  simp [question,preprocess_ok]

theorem undecidable (equiv : ∀ p, yes (make p) ↔ p.Self) :
    ¬ ∃ d : Decider, d.Solves (question make yes) := by
  rintro ⟨d,h⟩
  apply no_decider make yes equiv
  exact ⟨d,fun p => (h p.encode).imp_right fun z => z.trans (question_ok make yes p)⟩

theorem negative (equiv : ∀ p, yes (make p) ↔ p.Self) :
    ¬ ∃ r : Program, r.Language (fun w => ¬ question make yes w) := by
  rintro ⟨r,h⟩
  apply no_complement make yes equiv
  exact ⟨r,fun p => (h p.encode).trans (not_congr (question_ok make yes p))⟩

theorem self_undecidable : ¬ ∃ d : Decider, d.Solves (question id Program.Self) :=
  undecidable _ _ (fun _ => Iff.rfl)

end JCA.Turing.Diagonal
