import JCA.FixedSamples.Generate

namespace JCA.FixedSamples
open Constants LinearExamples Restricted

variable {S X B : Type} {rank : S → Nat} {m : Nat}

def Feasible {A : Type} (D C : Links A) (allowed : A → Column S m → Bool)
    (c : A → Column S m) :=
  (∀ p, allowed p (c p)) ∧ Agrees D (low ∘ c) ∧
    ∀ f : Column S m → S, Fixes f → Agrees D (f ∘ c) → Agrees C (f ∘ c)

variable [DecidableEq S]

def allowed (es : Samples rank X B) : Point X S → Column S es.length → Bool
  | .inl x, v => (Colouring.indices es.length).all fun i =>
      accepts (es.get i x) (high i v)
  | .inr a, v => flat v && decide (low v = a)

theorem allowed_iff (es : Samples rank X B) (c : Point X S → Column S es.length) :
    (∀ p, allowed es p (c p)) ↔
      (∀ s, c (.inr s) = diagonal s) ∧
      ∀ i x, accepts (es.get i x) (high i (c (.inl x))) := by
  constructor
  · intro h
    constructor
    · intro s
      obtain ⟨f,e⟩ := (Bool.and_eq_true ..).mp (h (.inr s))
      exact ((flat_iff _).mp f).trans (congrArg diagonal (of_decide_eq_true e))
    · exact fun i x => List.all_eq_true.mp (h (.inl x)) i (Colouring.mem_indices _)
  · rintro ⟨constants,pins⟩ (x|s)
    · exact List.all_eq_true.mpr fun i _ => pins i x
    · rw [constants]
      exact (Bool.and_eq_true ..).mpr ⟨flat_diagonal _,decide_eq_true rfl⟩

variable (only : ∀ s, rank s = 0)

omit [DecidableEq S] in
theorem read_iff {c : Point X S → Column S m} (rigid : ∀ s, c (.inr s) = diagonal s)
    {f : Column S m → S} (fixed : Fixes f) (E : Constraint rank X) :
    Holds E (generate only (c ∘ Sum.inl) f) ↔ Agrees (links E) (f ∘ c) := by
  rw [holds_iff only]
  have eq : extend (generate only (c ∘ Sum.inl) f) = f ∘ c := by
    funext p
    cases p with
    | inl => rfl
    | inr s => exact ((congrArg f (rigid s)).trans (fixed s)).symm
  rw [eq]

variable (D C : Constraint rank X) (es : Samples rank X B)

include only

/-- Complete each example independently, including repeated examples.
    The low component is a separate witness of the active premise. -/
theorem feasible_of_plain (yes : Plain D C es) :
    ∃ c, Feasible (links D) (links C) (allowed es) c := by
  obtain ⟨H,E,good,covers⟩ := yes
  obtain ⟨⟨x,active,hd⟩,entails⟩ := good ()
  obtain ⟨ys,all⟩ := Classical.skolem.mp (fun i => covers _ (es.get_mem i))
  let c : Point X S → Column S es.length := Sum.elim (collect x ys) diagonal
  have rigid (s) : c (.inr s) = diagonal s := rfl
  refine ⟨c,(allowed_iff es c).mpr ⟨rigid,?_⟩,?_,?_⟩
  · intro i a
    obtain ⟨ρ,eq⟩ := (all i).2
    change accepts (es.get i a) (label (ys i a))
    rw [accepts_iff only,eq]
    exact seen _ _
  · apply (read_iff only rigid low_fixes D).mp
    rw [show c ∘ Sum.inl = collect x ys from rfl,generate_low]
    exact hd
  · intro f fixed h
    exact (read_iff only rigid fixed C).mp
      (entails _ (map_projects only active (fun i => (all i).1) fixed)
        ((read_iff only rigid fixed D).mpr h))

variable (base : Tree rank) (xs : Programs.Roster X) (linear : Independent xs.items es)
include base linear

theorem feasible_answer {c} (ok : Feasible (links D) (links C) (allowed es) c) :
    let E := answer only xs.items (c ∘ Sum.inl)
    Ordinary D C (projects E) ∧ LinearExamples.Covers es (projects E) := by
  dsimp only
  rw [answer_exact only xs.complete]
  obtain ⟨pins,active,rel⟩ := ok
  obtain ⟨rigid,entries⟩ := (allowed_iff ..).mp pins
  constructor
  · intro _
    refine ⟨⟨_,⟨low,low_fixes,rfl⟩,(read_iff only rigid low_fixes D).mpr active⟩,?_⟩
    rintro _ ⟨f,fixed,rfl⟩ hd
    exact (read_iff only rigid fixed C).mpr (rel f fixed ((read_iff only rigid fixed D).mp hd))
  · intro e h
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    refine ⟨_,⟨high i,high_fixes i,rfl⟩,(inst_iff base xs _ (linear _ h) _).mpr ?_⟩
    exact fun a => (accepts_iff only _ _).mp (entries i a)

theorem plain_iff :
    Plain D C es ↔ ∃ c, Feasible (links D) (links C) (allowed es) c := by
  refine ⟨feasible_of_plain only D C es,?_⟩
  rintro ⟨c,good⟩
  exact ⟨_,_,feasible_answer only D C es base xs linear good⟩

end JCA.FixedSamples
