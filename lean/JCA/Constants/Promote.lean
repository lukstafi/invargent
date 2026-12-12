import JCA.Constants.Emit
import JCA.DAG.Certificate

namespace JCA.Constants.Verifier
open Pattern DAG Certificate

variable {S I : Type} {rank : S → Nat} {n : Nat}
    {u v : Mask n} {b : Bodies rank n}

def promote (b : Bodies rank n) : Mask n := Vector.ofFn fun i => self i (b i)

def extendsMask (u v : Mask n) : Bool :=
  (Space.fin n).list.all fun i => !u.get i || v.get i

@[simp] theorem promoted (i : Fin n) : universal (promote b) i ↔ b i = hole i := by
  simp [universal,promote,get_ofFn]

theorem extends_iff : extendsMask u v ↔ ∀ i, universal u i → universal v i := by
  rw [extendsMask,Space.all]
  apply forall_congr'
  intro i
  unfold universal
  cases u.get i <;> simp

theorem as_strategy (only : ∀ s, rank s = 0) (can : Canonical (universal u) b) :
    extendsMask u (promote b) ∧ Strategy (universal (promote b)) b := by
  refine ⟨extends_iff.mpr fun i hi => (promoted _).mpr (can.input i hi),
    fun i => (promoted i).mp,?_⟩
  intro j hj i occ
  cases e : b j with
  | node s args =>
    rw [e,leaf_eq only] at occ
    exact (no_lift _ _ occ).elim
  | hole x =>
    rw [e] at occ
    obtain rfl : i = x := occ
    obtain ⟨le,fixed⟩ := can.origin _ _ e
    have hi := (promoted _).mpr fixed
    have ne : i ≠ j := fun h => hj (h ▸ hi)
    exact ⟨hi,by omega⟩

theorem small (only : ∀ s, rank s = 0) (b : Bodies rank n) : Small b n := by
  refine ⟨List.ofFn b,?_,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩,by simp⟩
  intro g _ _ i
  have := i.isLt
  have := only g
  omega

/-- Guess which existential coordinates introduce free parameters.
    Treat these positions as extra inputs of the shared strategy.
    The original prefix still decides which inputs must be present. -/
theorem promotion (only : ∀ s, rank s = 0) (A : Alphabet rank) (u : Mask n)
    (D C : I → Constraint rank (Fin n)) :
    HasPrefixAnswer (universal u) D C ↔
      ∃ v b, extendsMask u v ∧ Strategy (universal v) b ∧ ∀ i, Checks (D i) (C i) b := by
  rw [prefix_patterns _ A]
  constructor
  · rintro ⟨_,P,fresh,ok⟩
    obtain ⟨Q,can,eq⟩ := normalize only A.base fresh
    obtain ⟨ext,s⟩ := as_strategy only can
    rw [← eq] at ok
    exact ⟨_,_,ext,s,fun i => (checks_iff A ..).mpr (ok i)⟩
  · rintro ⟨v,b,ext,s,checks⟩
    exact ⟨_,b,fun i hi => s.fresh i (extends_iff.mp ext i hi),
      fun i => (checks_iff A ..).mp (checks i)⟩

end JCA.Constants.Verifier
