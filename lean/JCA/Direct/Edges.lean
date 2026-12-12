import JCA.Monadic.Components

namespace JCA.Direct
open Monadic
variable {V X : Type} [DecidableEq V] [DecidableEq X]

def attach (tips : X → V) (x : X) : (V ⊕ X) × (V ⊕ X) :=
  (.inr x,.inl (tips x))

def projectsTo (tips : X → V) := Sum.elim id tips

def projected (tips : X → V) (es : List ((V ⊕ X) × (V ⊕ X))) :=
  es.map (Prod.map (projectsTo tips) (projectsTo tips))

/-- Keep the original variables as extra vertices. Choose their leaves
    by adding one edge each. -/
def Augments (tips : X → V) (es graph : List ((V ⊕ X) × (V ⊕ X))) :=
  ∀ p, p ∈ graph ↔ p ∈ es ∨ ∃ x, p = attach tips x

theorem augmented {tips : X → V} {es graph} (ok : Augments tips es graph)
    (a b : V ⊕ X) :
    classes graph a = classes graph b ↔
    classes (projected tips es) (projectsTo tips a) =
      classes (projected tips es) (projectsTo tips b) := by
  have lifted (u) : classes graph (.inl (projectsTo tips u)) = classes graph u := by
    cases u with
    | inl => rfl
    | inr x => exact (classes_ok graph (attach tips x)
        ((ok _).mpr (.inr ⟨x,rfl⟩))).symm
  constructor
  · intro eq
    apply sameClass (f := classes (projected tips es) ∘ projectsTo tips) _ eq
    intro p m
    rcases (ok _).mp m with h|⟨x,rfl⟩
    · exact classes_ok (projected tips es) _ (List.mem_map.mpr ⟨p,h,rfl⟩)
    · rfl
  · intro eq
    rw [← lifted a,← lifted b]
    apply sameClass (f := classes graph ∘ Sum.inl) _ eq
    intro p m
    obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
    exact (lifted _).trans ((classes_ok _ q ((ok _).mpr (.inl h))).trans (lifted _).symm)

theorem classes_step {a b x y : V} {es : List (V × V)} :
    let r := classes es
    classes ((a,b)::es) x = classes ((a,b)::es) y ↔
      r x = r y ∨ (r x = r a ∧ r y = r b) ∨ (r x = r b ∧ r y = r a) := by
  simp only [classes]
  split <;> split
  · simp_all
  · rename_i hx hy
    simp [hx,hy,Ne.symm hy,eq_comm]
  · rename_i hx hy
    simp [hx,hy]
  · simp_all

end JCA.Direct
