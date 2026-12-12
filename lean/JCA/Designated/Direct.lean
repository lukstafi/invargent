import JCA.Designated.Closed
import JCA.Designated.Witnesses

namespace JCA.Designated
open Pattern

variable {S B I : Type} {rank : S → Nat} {n : Nat}
    (U T : Mask n) [DecidablePred U] [DecidablePred T] (R : Read n B)
    [∀ i, DecidablePred (R i)]

instance inputDec : DecidablePred (input (B := B) U T)
  | .inr _ => isTrue trivial
  | .inl i => inferInstanceAs (Decidable (retained U T i))

instance seesDec : DecidableRel (leading (B := B) U).sees
  | .inl _, .inr _ | .inr _, .inr _ => isTrue trivial
  | .inr _, .inl _ => isFalse id
  | .inl i, .inl j => inferInstanceAs (Decidable (j < i))

instance directSrc : DecidablePred (direct U T R).source := inputDec U T

instance directRead : DecidableRel (direct U T R).sees
  | .inr _, _ => isFalse id
  | .inl i, y => by
    change Decidable (if T i then R i y else (leading U).sees (.inl i) y)
    split <;> infer_instance

variable (bs : List B)

def closed : Bool := decide (∀ i, T i → ∀ e, ¬ U e → R i (.inl e) →
  ∀ y ∈ variables n bs, input U T y → (leading U).sees (.inl e) y → R i y)

theorem closed_test (all : ∀ b, b ∈ bs) : closed U T R bs ↔ Closed U T R := by
  rw [closed,decide_eq_true_eq]
  exact ⟨fun h i t e x r y => h i t e x r y (all_variables all y),
    fun h i t e x r y _ => h i t e x r y⟩

variable [DecidableEq S] [DecidableEq B] (base : Tree rank) (E : Matrix rank n B)

/-- Closed policies need only one ordinary MGU. Its residual assignment
    gives the witness at every substituted coordinate. -/
def fast : Option (Witness rank n B) :=
  ((direct U T R).solve (variables n bs) base E).map fun V i => V (.inl i)

theorem fast_iff (A : Alphabet rank) (all : ∀ b, b ∈ bs) (ok : Closed U T R) :
    (fast U T R bs base E).isSome ↔ Leading U T R E := by
  rw [fast,Option.isSome_map',Information.solve_iff _ _ _ _ (all_variables all) A,
    closed_iff A ok]

theorem fast_sound (A : Alphabet rank) (all : ∀ b, b ∈ bs) {w}
    (yes : fast U T R bs base E = some w) : With U T R E w := by
  obtain ⟨V,h,rfl⟩ := Option.map_eq_some'.mp yes
  obtain ⟨scope,wins⟩ := Information.solve_sound _ _ _ _ (all_variables all) h
  exact direct_with A scope wins

def find : Option (Witness rank n B) :=
  if closed U T R bs then fast U T R bs base E else synthesize U T R E base

theorem find_iff (A : Alphabet rank) (all : ∀ b, b ∈ bs) :
    (find U T R bs base E).isSome ↔ Leading U T R E := by
  unfold find
  split
  · rename_i yes
    exact fast_iff U T R bs base E A all ((closed_test U T R bs all).mp yes)
  · exact synthesize_iff U T R E base A

theorem find_sound (A : Alphabet rank) (all : ∀ b, b ∈ bs) {w}
    (yes : find U T R bs base E = some w) : With U T R E w := by
  unfold find at yes
  split at yes
  · exact fast_sound U T R bs base E A all yes
  · exact (testWith_iff U T R E A w).mp (List.find?_some yes)

end JCA.Designated
