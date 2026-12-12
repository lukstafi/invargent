import JCA.Constants.Palette

namespace JCA.Constants
open Pattern Colouring

variable {S H : Type} {rank : S → Nat} {n m k : Nat}

namespace Pair
variable (K : Pair rank) (G : Graph n m)

/-- FSCD, constants-only case of Theorem monadic. The only arity
    restrictions are on the two distinguished symbols. -/
theorem reduction (k : Nat) :
    HasAnswer (K.D G k) (K.C k n) ↔ Uses G k := by
  rw [answers_are_patterns .vertices (xs := indices (k+n)) mem_indices]
  constructor
  · rintro ⟨_,_,yes⟩
    obtain ⟨c,proper,_⟩ := recover yes
    exact ⟨c,proper⟩
  · rintro ⟨c,proper⟩
    exact ⟨_,_,K.construct G proper⟩

variable {U : Names k n → Prop}

theorem template_fresh (out : ∀ v, ¬U (vertex k v)) (c : Fin n → Fin k) :
    Fresh U (template rank c) := by
  intro i
  cases i using Fin.addCases with
  | right v => exact fun u => (out _ u).elim
  | left h =>
    intro _
    refine ⟨h,template_palette ..,?_⟩
    intro j
    cases j using Fin.addCases with
    | left l =>
      intro lt occ
      have e : h = l := by simpa [palette,template,occurs] using occ
      subst l
      omega
    | right v =>
      intro lt
      have : Fin.castAdd n h < Fin.natAdd k v := palette_before h v
      omega

/-- The standard numbering puts the palette first. Consequently a
    universal vertex cannot be assigned any of its colours. All palette
    positions may independently be universal or existential. -/
theorem prefix_reduction (U : Names k n → Prop) :
    HasPrefixAnswer U (K.D G k) (K.C k n) ↔ Uses G k ∧ ∀ v, ¬ U (vertex k v) := by
  rw [prefix_patterns U K.alphabet]
  constructor
  · rintro ⟨_,P,fresh,yes⟩
    obtain ⟨c,proper,matchColour⟩ := recover yes
    refine ⟨⟨c,proper⟩,fun v u => ?_⟩
    obtain ⟨p,e,earlier⟩ := fresh _ u
    obtain ⟨q,bare,h⟩ := matchColour v
    have eq := hole.inj (e.symm.trans bare)
    apply earlier _ (palette_before (c v) v)
    rw [h,eq]
    exact rfl
  · rintro ⟨⟨c,proper⟩,out⟩
    exact ⟨_,template rank c,template_fresh out _,K.construct G proper⟩

theorem three_colours :
    HasAnswer (K.D G 3) (K.C 3 n) ↔ G.Colourable := K.reduction G 3

theorem existential :
    HasPrefixAnswer (fun _ => False) (K.D G 3) (K.C 3 n) ↔ G.Colourable :=
  (plain_iff K.alphabet _ _).symm.trans (K.three_colours G)

theorem universal_palette :
    HasPrefixAnswer (fun i => i.val < 3) (K.D G 3) (K.C 3 n) ↔ G.Colourable := by
  rw [prefix_reduction]
  exact and_iff_left (by intro v; simp [vertex])

end Pair
end JCA.Constants
