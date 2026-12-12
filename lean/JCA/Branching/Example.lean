import JCA.Branching.Chains
import JCA.Branching.Freeze
import JCA.Branching.Pack

/- FSCD cor:example. Row false is the implication. Row true records
   the extra partial example by joining premise and conclusion. -/
namespace JCA.Branching
open Binary Binary.Signature Binary.Problem

variable {S V X G I H : Type} {r : S → Nat}

def exampleD (D C : Bool → Constraint arity V) : Bool → Constraint arity V
  | false => D false
  | true => packed (D true ++ C true)

def exampleC (C : Bool → Constraint arity V) : Bool → Constraint arity V
  | false => C false
  | true => []

def Required (D C : Bool → Constraint r V) (A : Relation r V) :=
  (∃ g, A g ∧ Holds (D false) g) ∧
  (∀ g, A g → Holds (D false) g → Holds (C false) g) ∧
  ∃ g, A g ∧ Holds (D true) g ∧ Holds (C true) g

theorem required_iff (P : Padding r) (D C : Bool → Constraint arity V) (A : Relation r V) :
    Answers (P.rows (exampleD D C)) (P.rows (exampleC C)) A ↔ Required (P.rows D) (P.rows C) A := by
  have combined (g : V → Tree r) :
      Holds (P.rows (exampleD D C) true) g ↔ Holds (P.rows D true) g ∧ Holds (P.rows C true) g := by
    rw [Padding.rows,exampleD,Frames.unpack_terms P.pad_keeps]
    simp [Padding.rows,Frames.translate,Holds,or_imp,forall_and]
  constructor
  · intro h
    obtain ⟨g,mem,sat⟩ := (h true).1
    exact ⟨(h false).1,(h false).2,g,mem,(combined g).mp sat⟩
  · rintro ⟨sat,rel,g,mem,d,c⟩ row
    cases row
    · exact ⟨sat,rel⟩
    · exact ⟨⟨g,mem,(combined g).mpr ⟨d,c⟩⟩,fun _ _ _ _ h => by cases h⟩

namespace Padding
variable (P : Padding r) {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq I] (E : R.Index)

/-- The implication still holds on any specialization. Freeze just the
    non-slot parameters at the example. The other witness can be rebuilt,
    and now the example row determines every parameter that matters. -/
theorem specialize_example {C : Bool → Constraint arity R.Var} {p : R.Var → Pattern r X}
    (h : Required (P.rows E.D) (P.rows C) (inst p)) :
    ∃ q : R.Var → Pattern r X, Answers (P.rows E.D) (P.rows C) (inst q) := by
  obtain ⟨⟨g,⟨ω,eq⟩,pre⟩,rel,t,⟨ξ,et⟩,ex,post⟩ := h
  rw [funext eq] at pre
  rw [funext et] at ex post
  have ok : P.Compatible E p := by
    intro b; cases b
    · exact ⟨ω,pre⟩
    · exact ⟨ξ,ex⟩
  have solved := (ok.solves true ξ).mpr ex
  let D := ok.rowDefs true
  let q := fun v => (p v).sub (D.freeze ξ)
  refine ⟨q,?_⟩
  intro b
  cases b
  · obtain ⟨θ,next,ext⟩ := (ok.rowDefs false).extend ((ok.solves false ω).mpr pre) ξ
    have mem : inst q (fun v => (p v).eval θ) :=
      (D.freeze_iff p ξ _).mpr ⟨θ,ext,fun _ => rfl⟩
    refine ⟨⟨_,mem,(ok.solves false θ).mp next⟩,?_⟩
    intro g member
    obtain ⟨ρ,_,same⟩ := (D.freeze_iff p ξ g).mp member
    exact rel g ⟨ρ,same⟩
  · refine ⟨⟨_,(D.freeze_iff p ξ _).mpr ⟨ξ,fun _ _ => rfl,fun _ => rfl⟩,ex⟩,?_⟩
    intro g member sat
    obtain ⟨ρ,outside,same⟩ := (D.freeze_iff p ξ g).mp member
    rw [funext same] at sat ⊢
    have equal := D.agree ((ok.solves true ρ).mpr sat) solved outside
    rwa [equal]

theorem partial_iff (C : Bool → Constraint arity R.Var) :
    HasAnswer (P.rows (exampleD E.D C)) (P.rows (exampleC C)) ↔
    HasAnswer (P.rows E.D) (P.rows C) := by
  rw [answers_are_patterns false E.variables.complete,answers_are_patterns false E.variables.complete]
  constructor
  · rintro ⟨X,p,h⟩
    obtain ⟨q,ok⟩ := P.specialize_example E ((required_iff P E.D C _).mp h)
    exact ⟨X,q,ok⟩
  · rintro ⟨X,p,h⟩
    obtain ⟨g,mem,ex⟩ := (h true).1
    exact ⟨X,p,(required_iff P E.D C _).mpr
      ⟨(h false).1,(h false).2,g,mem,ex,(h true).2 g mem ex⟩⟩

variable {J K : Type} [DecidableEq J] [DecidableEq K] (M : Chains.System J K X)

/-- One implication plus one required partial example suffices, over
    every branching target, for the same finite SREU reduction. -/
theorem example_reduction :
    HasAnswer (P.rows (exampleD M.compile.D M.compile.C)) (P.rows (exampleC M.compile.C)) ↔
      ∃ d, M.Solves d :=
  (P.partial_iff M.compile M.compile.C).trans (P.chains M)

theorem example_shape (b : Bool) :
    (P.rows (exampleD M.compile.D M.compile.C) b).length = 1 ∧
    (P.rows (exampleC M.compile.C) b).length = (if b then 0 else 1) := by
  rw [row_length,row_length]
  cases b
  · exact M.shape false
  · exact ⟨rfl,rfl⟩

end Padding
end JCA.Branching
