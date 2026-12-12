import JCA.LocalSlots.Solve

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}
variable [DecidableEq S] {d : Nat} {table : List (Packet r)}
    (P : Program r X) [db : ∀ i, DecidableEq (P.β i)] [dg : ∀ i, DecidableEq (P.γ i)]

attribute [local instance] Decision.termEq

def number := count P.xs.items (profile P)

def limit (table : List (Packet r)) := 1 + (table.map List.length).foldr max 0

omit [DecidableEq S] in
theorem nonzero (table : List (Packet r)) : 0 < limit table := by unfold limit; omega

theorem enough {xs : Packet r} (h : xs ∈ table) (i : Profile r) :
    count xs Prod.fst i ≤ limit table := by
  apply Nat.le_trans (List.length_filter_le _ _)
  exact Nat.le_trans (le_max (List.mem_map.mpr ⟨_,h,rfl⟩)) (Nat.le_add_left _ _)

theorem clip_more {k a b : Nat} (pos : 0 < k) (bound : a ≤ k) :
    More a b ↔ More a (min k b) := by unfold More; omega

def clipped (k : Nat) (i : Profile r) := min k (number P i)

theorem test_clipped {xs : Packet r} (mem : xs ∈ table) :
    applicable P xs = true ↔
      ∀ i, More (count xs Prod.fst i) (clipped P (limit table) i) := by
  rw [applicable,fits_iff,Below]
  exact forall_congr' (fun i => clip_more (nonzero _) (enough mem _))

/-- A threshold makes any larger number of copies indistinguishable
    from exactly that many, provided both sets of declarations satisfy
    the hidden-index condition. -/
def Threshold (r : S → Nat) (d k : Nat) :=
  ∀ {X Y : Type} (P : Program r X) [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)] (M : Program r Y) [∀ i, DecidableEq (M.β i)]
    [∀ i, DecidableEq (M.γ i)],
    Restricted.NoCross P → Restricted.Bounded P d → Clear P →
    Restricted.NoCross M → Restricted.Bounded M d → Clear M →
    (∀ i, clipped P k i = clipped M k i) →
    (HasPrefixAnswer P.univ P.premise P.conclusion ↔
      HasPrefixAnswer M.univ M.premise M.conclusion)

theorem pick_raw (B : Basis r d table) (sep : Restricted.NoCross P)
    (ht : Restricted.Bounded P d) (syms : Roster S) :
    (pick P table).isSome = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion :=
  (inhabits P B sep ht syms (fun _ _ => False) (fun _ => True)).trans
    (Restricted.Equivalence.raw _ _ _ _).symm

theorem threshold (syms : Roster S) (B : Basis r d table) :
    Threshold r d (limit table) := by
  intro X Y P db dg M eb eg sep ht clearP apart small clearM eq
  rw [← pick_raw P B sep ht syms,← pick_raw M B apart small syms,present,present,
    and_iff_right clearP,and_iff_right clearM]
  refine exists_congr fun xs => and_congr_right fun mem => ?_
  rw [test_clipped P mem,test_clipped M mem,funext eq]

theorem finite_threshold (r : S → Nat) (syms : Roster S) (d : Nat) :
    ∃ k, Threshold r d k := by
  obtain ⟨_,B⟩ := finite_basis r syms d
  exact ⟨_,threshold syms B⟩

end JCA.LocalSlots
