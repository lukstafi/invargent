import JCA.Repeated.CM2
import JCA.Repeated.Growth

namespace JCA.Repeated.CM2
open Binary Branching LinearExamples Certificate

variable (M : Code) {S : Type} {r : S → Nat} (P : Padding r)

def pcs : Cover (Address M) := ⟨names _,mem_names⟩

def machine := (program M).compile (pcs M)

def family := ((machine M).template (History.alphabet (pcs M)) P).onInput
  (fun v => Program.enter (view M v))

/-- The configuration and the code are arbitrary. The latter fixes
    all parameters of the example, as well as the entire premise. -/
theorem reduction (x : Point) :
    (family M P).Asked x ↔ Terminates M x :=
  (Template.on_asked _ _ x).trans
    (((machine M).reduction _ P _).trans (((program M).run_iff (pcs M) _).trans (exact_run M x)))

theorem shape (x : Point) : (family M P).Shape x :=
  (Template.on_shape _ _ x).mpr ((machine M).shape _ P _)

theorem split (x : Point) : (family M P).Split x :=
  (Template.on_split _ _ x).mpr ((machine M).split _ P _)

theorem linear (pc m : Nat) : ((family M P).onInput (fun n => ⟨pc,n,m⟩)).Affine :=
  (machine M).linear _ P (some (addr M pc)) m

include P in
theorem fixed :
    ∃ p, ∃ T : Template Point r p, ∀ x,
      (Prefix (U 6 p) T.premise (T.conclusion x) [T.exampleTree] ↔ Terminates M x) ∧
        T.Shape x ∧ T.Split x :=
  ⟨_,family M P,fun x => ⟨reduction M P x,shape M P x,split M P x⟩⟩

theorem search_iff [DecidableEq S] (letters : Cover S) (x : Point) :
    (∃ k, ((family M P).search letters.items x k).isSome = true) ↔ Terminates M x :=
  ((family M P).search_iff letters.items letters.complete P.alphabet x).trans (reduction M P x)

end JCA.Repeated.CM2
