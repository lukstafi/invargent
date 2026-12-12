import JCA.LocalSlots.Labels

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

/-- K₀, K₀(U₀), K₁, K₁(U₁), each numbered independently.
    Sharing inside a component is retained. -/
abbrev Profile (r : S → Nat) :=
  (Pattern r Nat × Pattern r Nat) × (Pattern r Nat × Pattern r Nat)

attribute [local instance] Decision.termEq

def same [DecidableEq S] : DecidableEq (Profile r) := inferInstance

variable (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def shape (i : Bool) (x : X) := (norm (P.K i x),norm (combined P i x))
def profile (x : X) : Profile r := (shape P false x,shape P true x)

variable (M : Program r Y) [∀ i, DecidableEq (M.β i)] [∀ i, DecidableEq (M.γ i)]

theorem same_shape {x : X} {y : Y} (eq : profile P x = profile M y) (i : Bool) :
    shape P i x = shape M i y := by
  cases i
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

theorem before_eq {x : X} {y : Y} (eq : profile P x = profile M y) (i : Bool) (t : M.Ty) :
    Matches (Before P M i x) t ↔ Matches (Before M M i y) t := by
  rw [Before,Before,← matches_norm M.R,← matches_norm M.R M.extend (M.K i y)]
  rw [show norm (P.K i x) = norm (M.K i y) from congrArg Prod.fst (same_shape P M eq i)]

theorem after_eq {x : X} {y : Y} (eq : profile P x = profile M y) (i : Bool) (t : M.Ty) :
    Matches (After P M i x) t ↔ Matches (After M M i y) t := by
  rw [After,After,← matches_norm M.R,← matches_norm M.R M.extend (combined M i y)]
  rw [show norm (combined P i x) = norm (combined M i y) from
    congrArg Prod.snd (same_shape P M eq i)]

/-- Every requested position is copied from some source position, and
    no source test is lost. Multiple target positions may repeat one
    copy, including its links to the rest of the answer. -/
def Copies (q : X → M.Term H) (p : Y → M.Term H) :=
  (∀ x, ∃ y, profile P x = profile M y ∧ q x = p y) ∧
  (∀ y, ∃ x, profile P x = profile M y ∧ q x = p y)

theorem repeat_local {q : X → M.Term H} {p : Y → M.Term H}
    (h : Copies P M q p) (ok : Local P M q) : Local M M p := by
  intro i
  constructor
  · obtain ⟨θ,k⟩ := (ok i).1
    refine ⟨θ,fun y => ?_⟩
    obtain ⟨x,e,f⟩ := h.2 y
    rw [← f]
    exact (before_eq P M e i _).mp (k x)
  · intro θ k y
    have all (x : X) : Matches (Before P M i x) ((q x).eval θ) := by
      obtain ⟨z,e,f⟩ := h.1 x
      rw [f]
      exact (before_eq P M e i _).mpr (k z)
    obtain ⟨x,e,f⟩ := h.2 y
    rw [← f]
    exact (after_eq P M e i _).mp ((ok i).2 θ all x)

theorem replicate {q : X → P.Term H} {p : Y → M.Term H}
    (sep : Restricted.NoCross P) (ok : Restricted.Accept P q)
    (apart : Restricted.NoCross M) (hidden : Clear M)
    (h : Copies P M (fun x => (load M).term ((save P).term (q x))) p) :
    Restricted.Accept M p :=
  accept M apart hidden (repeat_local P M h (transport P M ok sep))

end JCA.LocalSlots
