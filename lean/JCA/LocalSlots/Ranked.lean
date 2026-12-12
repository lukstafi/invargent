import JCA.LocalSlots.Decode
import JCA.LocalSlots.Height

namespace JCA.LocalSlots.Ranked
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {k p d : Nat}

namespace Key
variable (A : Key r k p) (P : Program r X)

theorem frame_height (s : Symbol (Code k p)) :
    Decision.height ((A.down P).frame s) ≤ p+2 := by
  cases s with
  | original c => exact A.short P c
  | tag | field | result | arrow =>
    rw [← Decision.height_iff]
    exact fun _ => trivial

theorem growth (q : (A.rename P).Term H) {n : Nat} (h : Decision.height q ≤ n) :
    Decision.height ((A.down P).term q) ≤ (p+2)*n := by
  rw [← Decision.height_iff] at h
  induction n generalizing q with
  | zero => cases h
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    cases q with
    | hole => exact Nat.le_trans (Nat.succ_pos _) (Nat.le_add_right _ _)
    | node s f =>
      rw [Frames.term]
      exact Nat.le_trans (bound_sub _ _ fun j => ih _ (h j))
        (Nat.add_le_add_right (A.frame_height P s) _)

include A in
theorem transfer {n : Nat} (bound : HeightBound (rank k p) d n) :
    HeightBound r d ((p+2)*n) := by
  intro X H P sep ht q ok
  obtain ⟨_,a,yes,b⟩ := bound _ (A.separate P sep) (A.bounded P ht) _ (A.lift_accept P ok)
  exact ⟨_,_,A.drop_accept P yes,fun x => A.growth P (a x) (b x)⟩

/-- The auxiliary alphabet may contain symbols at arities absent from
    the original vocabulary. Pull them back using non-erasing frames. -/
theorem rename_iff (symbols : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.Inhabits P symbols Γ inv ↔ Core.Inhabits (A.rename P) (syms k p) Γ inv := by
  rw [← Restricted.exists_iff,← Restricted.exists_iff]
  exact ⟨fun ⟨_,_,ok⟩ => ⟨_,_,A.lift_accept P ok⟩,fun ⟨_,_,ok⟩ => ⟨_,_,A.drop_accept P ok⟩⟩

end Key

/-- Uniform even over all alphabets and arity assignments with fixed
    bounds k,p. T and E arities and all quantifier lists may grow. -/
def Uniform (k p d n : Nat) :=
  ∀ {S : Type} (r : S → Nat) (symbols : Roster S),
    symbols.items.length ≤ k → (∀ s, r s ≤ p) → HeightBound r d n

theorem uniform (k p d : Nat) : ∃ n, Uniform k p d n := by
  classical
  obtain ⟨n,h⟩ := finite_height (rank k p) (syms k p) d
  exact ⟨_,fun r syms len small => (number syms len small).transfer h⟩

theorem search_iff (P : Program r X) [DecidableEq S] [DecidableEq X]
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]
    (symbols : Roster S) {n} (bound : Uniform k p d n)
    (len : symbols.items.length ≤ k) (arity : ∀ s, r s ≤ p)
    (sep : Restricted.NoCross P) (ht : Restricted.Bounded P d) :
    (search P symbols n).isSome = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion :=
  (LocalSlots.search_iff P symbols n (bound r symbols len arity) sep ht
    (fun _ _ => False) (fun _ => True)).trans
      (Restricted.Equivalence.raw _ _ _ _).symm

end JCA.LocalSlots.Ranked
