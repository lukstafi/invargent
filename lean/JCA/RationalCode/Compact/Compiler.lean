import JCA.RationalCode.Compact.Transfer
import JCA.RationalCode.Compiler
import JCA.RationalWire.Pack

namespace JCA.RationalCode.Compact
open RationalReplay RationalWire
variable {X Q : Type} [DecidableEq X] (xs : Binary.Cover X) (qs : Binary.Cover Q)
  (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X))

def alphabet : Binary.Cover Letter :=
  ⟨[.zero,.bin false,.bin true],by
    intro f
    cases f with
    | zero => simp
    | bin b => cases b <;> simp⟩

def language : RationalWire.Alphabet arity := ⟨.zero,rfl,.bin false,rfl⟩

def wire : Code (RationalTrees.arity (X := X)) where
  tag := (RationalTrees.Pins.letters xs).number
  inj := (RationalTrees.Pins.letters xs).number_inj
  phase := RationalTrees.Pins.second
  base := .atom
  nullary := rfl

def compile :=
  Answer (RationalWire.roster xs qs).items
    ((wire xs).pin ∘ side p false) ((wire xs).pin ∘ side p true)
    ((wire xs).equations (output xs false (C false)))
    ((wire xs).equations (output xs true (C true)))

theorem compile_iff (ok : Admissible p) :
    compile xs qs p C ↔ RationalWire.compile xs qs p C :=
  (wire xs).transfer (RationalWire.roster xs qs) (internals xs)
    (opposite ok) (fun v w => separated v w ok)

def plain :=
  language.plain (RationalWire.roster xs qs).items
    ((wire xs).pin ∘ side p false) ((wire xs).pin ∘ side p true)
    ((wire xs).equations (output xs false (C false)))
    ((wire xs).equations (output xs true (C true)))

theorem plain_iff (ok : Admissible p) :
    (plain xs qs p C).Yes ↔ RationalWire.compile xs qs p C :=
  (language.valid _ _ _ _ _).trans (compile_iff xs qs p C ok)

end JCA.RationalCode.Compact
