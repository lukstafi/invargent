import JCA.Repeated.Split

namespace JCA.Repeated
open Binary Branching LinearExamples Certificate

variable {S G X : Type} {r : S → Nat} {p k : Nat} {L : Layout (G ⊕ Unit)}

/-- A family with fixed prefix, premise and example. Only the conclusion
    has an argument of type X. -/
structure Template (X : Type) (r : S → Nat) (p : Nat) where
  inputs : Fin p → Tree r
  premise : Constraint r (Names 6 p)
  conclusion : X → Constraint r (Names 6 p)

namespace Template

variable (T : Template X r p)

def exampleTree := sample 6 T.inputs

def Shape (x : X) :=
  T.premise.length = p ∧ (T.conclusion x).length = 1 ∧
  let vars := (names (6+p+2)).flatMap (fun v => (T.exampleTree v).vars)
  vars.count none = 2 ∧ (∀ i, vars.count (some i) = 1) ∧
  ¬ Restricted.Linear (names (6+p+2)) T.exampleTree

def Asked (x : X) :=
  Prefix (U 6 p) T.premise (T.conclusion x) [T.exampleTree]

def Split (x : X) :=
  Prefix (U 6 p) T.premise (T.conclusion x) [splitSample 6 T.inputs]

def Top (x : X) :=
  HasPrefixAnswer (U 6 p)
    (branches T.premise (pins 6 T.inputs ++ link 6 p))
    (branches (T.conclusion x) [])

def Two (x : X) :=
  HasPrefixAnswer (U 6 p)
    (branches T.premise (pins 6 T.inputs))
    (branches (T.conclusion x) (link 6 p))

end Template

namespace Rules

variable (R : Rules L k) (P : Padding r) (s : X → Source L (Fin 6)) (t : Source L (Fin 6))

def template : Template X r (k+k+1) where
  inputs := R.arguments P
  premise := (R.row P t t).premise
  conclusion x := (R.row P (s x) t).conclusion

theorem template_asked (x : X) : (R.template P s t).Asked x ↔ R.Possible (s x) t :=
  R.reduction P (s x) t

theorem template_shape (x : X) : (R.template P s t).Shape x := R.shape P (s x) t

theorem template_split (x : X) : (R.template P s t).Split x :=
  split_success P.alphabet (R.row P (s x) t)

theorem template_top (x : X) : (R.template P s t).Top x ↔ R.Possible (s x) t :=
  R.top_reduction P (s x) t

theorem template_two (x : X) : (R.template P s t).Two x ↔ R.Possible (s x) t :=
  R.two_reduction P (s x) t

end Rules
end JCA.Repeated
