import JCA.Colouring.SingleStrategy

namespace JCA.Colouring.Single
open Pattern Decision
variable {S : Type} {rank : S → Nat} {n : Nat} {U : Fin n → Prop} {u : Fin n}
    {D C : Constraint rank (Fin n)} {μ β : Bodies rank n} [DecidableEq S]

def equal (p q : Term rank n) : Bool :=
  match compareTerms p q with
  | .same => true
  | _ => false

theorem equal_iff (p q : Term rank n) : equal p q = true ↔ p = q := by
  constructor
  · have h := compare_spec p q
    unfold equal
    cases c : compareTerms p q <;> rw [c] at h
    · exact fun _ => h
    · intro; contradiction
    · intro; contradiction
  · rintro rfl
    simp [equal]

variable (base : Tree rank)

/-- Reconstruct a term using the visible input u at copies of G.
    The default on inaccessible rigid leaves keeps even a failing
    candidate scoped. -/
def decode (u : Fin n) (G : Term rank n) : Term rank n → Term rank n
  | .hole x => if equal (.hole x) G then hole u else lift base
  | .node g args =>
    if equal (.node g args) G then hole u
    else node g fun i => decode u G (args i)

theorem decode_scope (G p : Term rank n) (i : Fin n) (h : occurs i (decode base u G p)) :
    i = u := by
  induction p with
  | hole x =>
    rw [decode] at h
    split at h
    · exact h
    · exact (no_lift _ _ h).elim
  | node g args ih =>
    rw [decode] at h
    split at h
    · exact h
    · obtain ⟨j,hj⟩ := h
      exact ih j hj

theorem decode_ok {p : Term rank n} (h : Generated (μ u) p) :
    (decode base u (μ u) p).sub μ = p := by
  induction h with
  | copy =>
    generalize eq : μ u = t
    cases t <;> rw [decode,if_pos ((equal_iff _ _).mpr rfl),sub,eq]
  | make g args _ ih =>
    rw [decode]
    split
    · rename_i eq
      exact ((equal_iff _ _).mp eq).symm
    · simp only [sub,ih]

section
variable (U : Fin n → Prop) [DecidablePred U]

def strategy (u : Fin n) (μ β : Bodies rank n) : Bodies rank n :=
  fun j => if U j then hole j else if u < j then decode base u (μ u) (β j)
    else (β j).sub fun _ => lift base

theorem scope (visible : Visible U u) : Strategy U (strategy base U u μ β) := by
  refine ⟨fun i hi => if_pos hi,?_⟩
  intro j hj i occ
  rw [strategy,if_neg hj] at occ
  split at occ
  · have eq := decode_scope base _ _ i occ
    subst i
    exact ⟨visible.input,by assumption⟩
  · obtain ⟨_,_,bad⟩ := (occurs_sub ..).mp occ
    exact (no_lift _ _ bad).elim

theorem correct (visible : Visible U u) (sol : Solves (μ u) (equations U μ C) β)
    (early : Data u β) : Unifies C (fun i => (strategy base U u μ β i).sub μ) := by
  apply (factor (μ := μ) (β := β) U (scope base U visible) ?_).mpr sol.2
  intro j hj
  rw [strategy,if_neg hj]
  split
  · exact decode_ok base (sol.1 j)
  · have ne : j ≠ u := fun eq => hj (eq.symm ▸ visible.input)
    have h := early j (by omega)
    rw [closed_sub h,closed_sub h]

end
end JCA.Colouring.Single
