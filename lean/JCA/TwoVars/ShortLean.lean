import JCA.TwoVars.ShortLeanRules
import JCA.TwoVars.Short

namespace JCA.TwoVars.ShortLean
open Chains TwoRigid
variable {C S : Type} (P : Spec C S) (x : Data C)

/-- Retain the short goals verbatim and replace just the two sets
    of hypotheses. -/
def system : Chains.System Bool (Symbol C S) Bool :=
  { Short.system P x with rules := rules P }

theorem sound {d} (h : (system P x).Solves d) : (Short.system P x).Solves d :=
  fun b => weaken P (h b)

theorem complete (h : Aligned P x) : ∃ d, (system P x).Solves d := by
  obtain ⟨t,u,e,p,q⟩ := h
  obtain ⟨a,k,l⟩ := emit P p
  obtain ⟨b,m,n⟩ := emit P q
  let d : Bool → Raw C S := fun i => if i then .fork (source t) a else b
  refine ⟨d,?_⟩
  rintro (_|_)
  · exact .fork (.symm m) (.trans k (.symm m))
  · change Equates (rules P true) (.fork (source t) a)
      (.fork (state P.accept) (.fork (value d (TreeTest.literal (dst false x))) b))
    rw [TreeTest.value_literal,← e]
    exact .fork (check P t) (.trans l (.fork (.refl _) (.symm n)))

variable {Q A : Type} [DecidableEq A] (M : List (Stacks.Edge Q A))
  (qs : Binary.Cover Q) (as : Binary.Cover A) (s z : Stacks.Config Q A)

def pair := system (spec M z qs as) (paint M 0 (StackLog.record M s))

theorem reach : (∃ d, (pair M qs as s z).Solves d) ↔ Stacks.Run M s z := by
  constructor
  · rintro ⟨d,h⟩
    exact (Short.reach M qs as s z).mp ⟨d,sound _ _ h⟩
  · intro h
    exact complete _ _ ((aligned M z qs as s).mpr h)

open Turing Turing.Diagonal

def instanceOf (T : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A) (w : List A) :=
  pair (compile T qs as) (states qs as) as (start T w) goal

theorem halting (T : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A) (w : List A) :
    (∃ d, (instanceOf T qs as w).Solves d) ↔ T.Halts w :=
  (reach ..).trans (Turing.reduction T qs as w)

theorem form (T : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A) :
    let M := compile T qs as
    let P := spec M goal (states qs as) as
    ∀ w, let R := instanceOf T qs as w
      R.rules = rules P ∧ (∀ b, R.lhs b = output) ∧ R.rhs false = .fork a a ∧
      R.rhs true = .fork (.leaf (.inl (.check false P.accept)))
        (.fork (TreeTest.literal (dst false (paint M 0 (StackLog.record M (start T w))))) a) :=
  fun _ => ⟨rfl,fun _ => rfl,rfl,rfl⟩

def make (p : Program) : Instance :=
  ⟨_,instanceOf p.machine p.statesCover p.alphabet (p.word p.encode)⟩

theorem self_iff (p : Program) : Yes (make p) ↔ p.Self :=
  halting p.machine p.statesCover p.alphabet _

theorem no_decider : ¬ ∃ d : Decider, d.Decides make Yes :=
  Diagonal.no_decider make Yes self_iff

theorem no_negative : ¬ ∃ r : Program, r.Recognizes make (fun i => ¬ Yes i) :=
  Diagonal.no_complement make Yes self_iff

theorem undecidable : ¬ ∃ d : Decider, d.Solves (Diagonal.question make Yes) :=
  Diagonal.undecidable make Yes self_iff

end JCA.TwoVars.ShortLean
