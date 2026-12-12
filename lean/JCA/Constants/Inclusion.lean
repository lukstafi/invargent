import JCA.Constants.Emit

namespace JCA.Constants
open Pattern

variable {S H : Type} {rank : S → Nat} {n : Nat}
    {U : Fin n → Prop} {P : Fin n → Pattern rank H}
    {Q R : Fin n → Pattern rank (Fin n)}

/-- Does the left pattern describe only instances of the right one? -/
def Below (P : Fin n → Pattern rank H) (Q : Fin n → Pattern rank (Fin n)) :=
  ∀ i, P i = (Q i).sub P

theorem below_iff (only : ∀ s, rank s = 0) (A : Alphabet rank) (can : Canonical U Q) :
    Below P Q ↔ ∀ g, inst P g → inst Q g := by
  constructor
  · rintro h g ⟨θ,eq⟩
    refine ⟨fun j => (P j).eval θ,fun i => ?_⟩
    exact (eq i).trans ((congrArg (eval θ) (h i)).trans (eval_sub ..))
  · intro h i
    apply separate A
    intro θ
    let g := fun j => (P j).eval θ
    obtain ⟨b,hb⟩ := (emit_exact Q only can g).mpr (h g ⟨θ,fun _ => rfl⟩)
    rw [eval_sub]
    exact (emit_iff ..).mp hb i

theorem antisymm (only : ∀ s, rank s = 0) (q : Canonical U Q) (r : Canonical U R)
    (qr : Below Q R) (rq : Below R Q) : Q = R := by
  funext i
  have hi := qr i
  have hj := rq i
  cases e : R i with
  | node s args =>
    rw [e,leaf_eq only,sub_lift] at hi
    exact hi.trans (leaf_eq only s args).symm
  | hole y =>
    rw [e,sub] at hi
    rw [e] at hj
    cases f : Q i with
    | node => rw [f,sub] at hj; contradiction
    | hole x =>
      rw [f] at hi
      rw [f,sub] at hj
      have xy := (q.origin _ _ hi.symm).1
      have yx := (r.origin _ _ hj.symm).1
      rw [show x = y by omega]

/-- The canonical representation is unique even if the original
    answers used different names or different auxiliary variables. -/
theorem extensional (only : ∀ s, rank s = 0) (A : Alphabet rank)
    (q : Canonical U Q) (r : Canonical U R) : inst Q = inst R ↔ Q = R := by
  constructor
  · intro eq
    exact antisymm only q r ((below_iff only A r).mpr (fun _ => eq ▸ id))
      ((below_iff only A q).mpr (fun _ => eq.symm ▸ id))
  · exact congrArg inst

end JCA.Constants
