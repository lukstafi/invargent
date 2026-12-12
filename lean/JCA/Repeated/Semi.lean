import JCA.Repeated.Lower
import JCA.LinearExamples.Height

namespace JCA.Repeated
open LinearExamples Certificate

variable {S B : Type} {r : S → Nat} {n k : Nat} [DecidableEq S] [DecidableEq B]
  (letters : List S) (U' : Fin n → Prop) [DecidablePred U']
  (D C : Constraint r (Fin n)) (es : Samples r (Fin n) B)

/-- The stage index bounds height and number of parameters. No
    independence, height or sharing condition is imposed on the samples. -/
def stage (k : Nat) : Option (Constraint r (Fin n ⊕ Fin k)) :=
  ((pool r letters n k k).find? (verify U' D C es)).map (fun P => Decision.Finite.emit U' P)

theorem stage_sound (A : Alphabet r) {E : Constraint r (Fin n ⊕ Fin k)}
    (h : stage letters U' D C es k = some E) :
    Valid U' E ∧ Ordinary D C (projects E) ∧ LinearExamples.Covers es (projects E) := by
  obtain ⟨P,hit,rfl⟩ := Option.map_eq_some'.mp h
  exact verified U' D C es A (List.find?_some hit)

theorem semi_iff (all : ∀ s, s ∈ letters) (A : Alphabet r) :
    (∃ k, (stage letters U' D C es k).isSome = true) ↔ Prefix U' D C es := by
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨E,yes⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,E,stage_sound letters U' D C es A yes⟩
  · intro h
    obtain ⟨_,P,fresh,ordinary,covers⟩ := (LinearExamples.prefix_iff A _ _ _ _).mp h
    obtain ⟨k,Q,eq,scope,height⟩ := Decision.Finite.number U' P A fresh
    have fits : Fits Q k := fun i => (Decision.height_iff _).mp (height i)
    have mem := (pool_iff all k).mpr fits
    have pass := (verify_iff U' D C es A Q).mpr ⟨scope,eq.symm ▸ ordinary,eq.symm ▸ covers⟩
    refine ⟨k,?_⟩
    unfold stage
    cases hit : (pool r letters n k k).find? (verify U' D C es) with
    | none => exact (List.find?_eq_none.mp hit Q mem pass).elim
    | some => rfl

theorem semi_plain (all : ∀ s, s ∈ letters) (A : Alphabet r) :
    (∃ k, (stage letters (fun _ => False) D C es k).isSome = true) ↔ Plain D C es :=
  (semi_iff letters _ D C es all A).trans (plain_iff A D C es).symm

instance {h p : Nat} : DecidablePred (U h p) := fun _ => inferInstanceAs (Decidable (_ ∧ _))

namespace Template
variable {X : Type} {p : Nat} (T : Template X r p)

def search (x : X) := stage letters (U 6 p) T.premise (T.conclusion x) [T.exampleTree]

theorem search_iff (all : ∀ s, s ∈ letters) (A : Alphabet r) (x : X) :
    (∃ k, (T.search letters x k).isSome = true) ↔ T.Asked x :=
  semi_iff _ _ _ _ _ all A

end Template

namespace Machine
open Binary Branching

variable {Q : Type} [DecidableEq Q] (M : Machine Q) (qs : Cover Q) (P : Padding r)

theorem search_iff (all : ∀ s, s ∈ letters) (initial : Config Q) :
    (∃ k, ((M.template qs P).search letters initial k).isSome = true) ↔ M.Runs initial :=
  ((M.template qs P).search_iff letters all P.alphabet initial).trans (M.reduction qs P initial)

end Machine
end JCA.Repeated
