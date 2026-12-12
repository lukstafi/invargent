import JCA.Words.Marker
import JCA.Words.System

namespace JCA.Words
open Pattern
variable {A S H X : Type} {rank : S → Nat}

inductive Wire (X : Type) where
  | marker (b : Bool)
  | word (x : X) (b : Bool)
  | aux (x : X) (b : Bool)
deriving DecidableEq, Repr

inductive Row (A X : Type) where
  | split (b : Bool)
  | grow (x : X) (b : Bool)
  | pin (x : X) (b : Bool)
  | sync (x : X)
  | test (g : Gate A X)
deriving DecidableEq, Repr

namespace Row
open Wire

variable (s : Signature rank)

/-- The two instances of split swap a and g(a). The pair both
    separates the marker coordinates and makes each a parameter. -/
def premise : Row (Letter rank) X → Constraint rank (Wire X)
  | .split b => [⟨.hole (.marker b),lift s.base⟩,⟨.hole (.marker (!b)),lift s.tip⟩]
  | .grow x b => [⟨.hole (.marker b),step s.g (.hole (.aux x b))⟩]
  | .pin x b => [⟨.hole (.word x b),.hole (.aux x b)⟩]
  | .sync _ => [⟨.hole (.marker false),.hole (.marker true)⟩]
  | .test (.product _ y _) => [⟨.hole (.marker false),.hole (.word y true)⟩]
  | .test _ => []

def result : Row (Letter rank) X → Constraint rank (Wire X)
  | .split _ | .grow .. => []
  | .pin _ b => [⟨.hole (.marker b),lift s.base⟩]
  | .sync x => [⟨.hole (.word x false),.hole (.word x true)⟩]
  | .test (.unit x) => [⟨.hole (.word x false),.hole (.marker false)⟩]
  | .test (.letter a x y) => [⟨step a (.hole (.word x false)),.hole (.word y false)⟩]
  | .test (.product x _ z) => [⟨.hole (.word x false),.hole (.word z true)⟩]
  | .test (.copy x y) => [⟨.hole (.word x false),.hole (.word y false)⟩]

def values (P : Wire X → Pattern rank H) (θ : H → Tree rank) := fun x => (P x).eval θ

def Works (P : Wire X → Pattern rank H) (r : Row (Letter rank) X) :=
  (∃ θ, JCA.Holds (r.premise s) (values P θ)) ∧
  ∀ θ, JCA.Holds (r.premise s) (values P θ) → JCA.Holds (r.result s) (values P θ)

theorem answers_iff {I : Type} (rows : I → Row (Letter rank) X) (P : Wire X → Pattern rank H) :
    Answers (fun i => (rows i).premise s) (fun i => (rows i).result s) (inst P) ↔
      ∀ i, Works s P (rows i) := by
  constructor
  · intro ok i
    obtain ⟨⟨_,⟨θ,h⟩,pre⟩,rel⟩ := ok i
    rw [funext h] at pre
    exact ⟨⟨θ,pre⟩,fun σ => rel _ ⟨σ,fun _ => rfl⟩⟩
  · intro ok i
    obtain ⟨⟨θ,pre⟩,rel⟩ := ok i
    refine ⟨⟨_,⟨θ,fun _ => rfl⟩,pre⟩,?_⟩
    rintro _ ⟨σ,h⟩
    rw [funext h]
    exact rel σ

end Row
end JCA.Words
