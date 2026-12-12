import JCA.Colouring.SingleMatch
import JCA.Decision.Solve

namespace JCA.Colouring.Single
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat}

/-- Left names are flexible, right names stand for the rigid residuals
    of the premise. An ordinary MGU may orient an alias either way. -/
abbrev Name (n : Nat) := Fin n ⊕ Fin n
abbrev Subst (rank : S → Nat) (n : Nat) := Name n → Pattern rank (Name n)

def Solves (G : Term rank n) (E : Constraint rank (Name n)) (β : Bodies rank n) :=
  (∀ x, Generated G (β x)) ∧ Unifies E (Sum.elim β hole)

def bare (z : Name n) : Pattern rank (Name n) → Bool
  | .hole w => decide (w = z)
  | .node _ _ => false

def restore (ν : Subst rank n) (z : Name n) : Pattern rank (Name n) :=
  match (indices n).find? (fun i => bare z (ν (.inr i))) with
  | none => hole z
  | some i => hole (.inr i)

def template (ν : Subst rank n) (x : Fin n) := (ν (.inl x)).sub (restore ν)

variable {E : Constraint rank (Name n)} {β : Bodies rank n} {ν : Subst rank n}

theorem restore_eq (mgu : MGU E ν) (unif : Unifies E (Sum.elim β hole)) (z : Name n) :
    fill β (restore ν z) = Sum.elim β hole z := by
  unfold restore
  split
  · rfl
  · rename_i i h
    have b := List.find?_some h
    have eq := mgu.factors unif (.inr i)
    cases e : ν (.inr i) with
    | node => rw [e] at b; contradiction
    | hole w =>
      rw [e] at b eq
      have a : w = z := of_decide_eq_true b
      subst w
      exact eq.symm

theorem template_eq (mgu : MGU E ν) (unif : Unifies E (Sum.elim β hole)) (x : Fin n) :
    fill β (template ν x) = β x := by
  rw [fill,template,sub_sub]
  have h : (fun z => (restore ν z).sub (Sum.elim β hole)) = Sum.elim β hole :=
    funext (restore_eq mgu unif)
  rw [h]
  exact mgu.factors unif (.inl x)

/-- For any rigid solution, the restored templates express every
    output as a term in the remaining flexible variables. Replacing
    these variables preserves the equations, even if some rigid alias
    pointed to a flexible name in the ordinary MGU. -/
theorem specialize (mgu : MGU E ν) (unif : Unifies E (Sum.elim β hole))
    (γ : Bodies rank n) :
    Unifies E (Sum.elim (fun x => fill γ (template ν x)) hole) := by
  let δ := fun z => fill γ (restore ν z)
  have identity :
      Sum.elim (fun x => fill γ (template ν x)) hole = fun z => (ν z).sub δ := by
    funext z
    cases z with
    | inl x => exact sub_sub _ _ _
    | inr i =>
      have eq := mgu.factors unif (.inr i)
      cases e : ν (.inr i) with
      | node => rw [e] at eq; contradiction
      | hole w =>
        rw [e] at eq
        change hole i = fill γ (restore ν w)
        unfold restore
        split
        · rename_i no
          have bad := List.find?_eq_none.mp no i (mem_indices i)
          simp [e,bare] at bad
        · rename_i j _hj
          have v := restore_eq mgu unif w
          rw [restore,_hj] at v
          exact eq.symm.trans v.symm
  rw [identity]
  intro e mem
  rw [← sub_sub,← sub_sub,mgu.unifies _ mem]

variable [DecidableEq S]

def computed (base : Tree rank) (G : Term rank n) (ν : Subst rank n) : Bodies rank n :=
  let ts := (indices n).map (template ν)
  fun x => fill (candidate base G ts) (template ν x)

theorem computed_iff (base : Tree rank) (G : Term rank n) (mgu : MGU E ν) :
    Solves G E (computed base G ν) ↔ ∃ β, Solves G E β := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨β,gen,unif⟩
  refine ⟨?_,specialize mgu unif _⟩
  intro x
  apply candidate_good base G _ gen
  · intro p mem
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    rw [template_eq mgu unif]
    exact gen _
  · exact List.mem_map.mpr ⟨x,mem_indices _,rfl⟩

end JCA.Colouring.Single
