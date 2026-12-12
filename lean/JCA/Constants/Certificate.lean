import JCA.Constants.Promote
import JCA.DAG.CommonRun

namespace JCA.Constants.Verifier
open DAG Certificate

variable {S : Type} {rank : S → Nat} {n m k t : Nat}
    {D C : Fin t → Constraint rank (Fin n)} {F : Family rank n m t}
    {b : Bodies rank n} {B : Plan rank n k}

def blank (F : Family rank n m t) : Problem rank n m := ⟨F.nodes,[],[]⟩

theorem blank_rep (h : F.Represents D C) : (blank F).Represents [] [] := by
  obtain ⟨a,den,_⟩ := h
  exact ⟨a,den,rfl,rfl⟩

variable [DecidableEq S]

/-- The blank row checks scope even for an empty family. Each actual
    implication is checked separately on a fresh copy of the graph. -/
def verify (u v : Mask n) (F : Family rank n m t) (B : Plan rank n k) : Bool :=
  extendsMask u v &&
    (check v (blank F) B && (Family.rows t).all fun i => check v (F.row i) B)

theorem verify_iff (A : Alphabet rank) (u v : Mask n)
    (h : F.Represents D C) (db : B.Realizes b) :
    verify u v F B ↔
      extendsMask u v ∧ Strategy (universal v) b ∧ ∀ i, Checks (D i) (C i) b := by
  have yes : Checks [] [] b :=
    (checks_iff A ..).mpr ⟨⟨_,⟨fun _ => A.base,fun _ => rfl⟩,by simp [Holds]⟩,by simp [Holds]⟩
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,
    check_iff_of_realizes A v (blank_rep h) db,and_iff_left yes,Family.rows,Space.all]
  exact ⟨fun ⟨e,s,c⟩ => ⟨e,s,fun i => ((check_iff_of_realizes A v (h.row i) db).mp (c i)).2⟩,
    fun ⟨e,s,c⟩ => ⟨e,s,fun i => (check_iff_of_realizes A v (h.row i) db).mpr ⟨s,c i⟩⟩⟩

theorem certificate (only : ∀ s, rank s = 0) (A : Alphabet rank) (u : Mask n)
    (h : F.Represents D C) :
    HasPrefixAnswer (universal u) D C ↔
      ∃ v k, k ≤ n ∧ ∃ B : Plan rank n k, verify u v F B := by
  rw [promotion only A]
  constructor
  · rintro ⟨v,b,e,s,c⟩
    obtain ⟨k,le,B,db⟩ := has_plan (small only b)
    exact ⟨v,k,le,B,(verify_iff A u v h db).mpr ⟨e,s,c⟩⟩
  · rintro ⟨v,k,_,B,ok⟩
    have ord := (DAG.accepted A ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp ok).2).1).2
    have db : B.Realizes (fun i => ord.expand (B.roots.get i)) := ⟨_,ord.denotes,fun _ => rfl⟩
    exact ⟨v,_,(verify_iff A u v h db).mp ok⟩

end JCA.Constants.Verifier
