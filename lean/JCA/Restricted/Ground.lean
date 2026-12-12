import JCA.Restricted.Pinned

namespace JCA.Restricted
open Programs Pattern

variable {S X H Y : Type} {r : S → Nat} (P : Program r X)

/-- No occurrence of the fresh result constructor. -/
def Clean : P.Ty → Prop
  | .node s args => s ≠ .result ∧ ∀ i, Clean (args i)

theorem clean_variable (p : P.Term H) (ρ : H → P.Ty)
    (ok : Clean P (p.eval ρ)) {y : H} (o : occurs y p) : Clean P (ρ y) := by
  induction p with
  | hole x => cases (show y = x from o); exact ok
  | node s args ih =>
    obtain ⟨j,h⟩ := o
    rw [eval,Clean] at ok
    exact ih j (ok.2 j) h

theorem clean_result : ¬ Clean P P.R := by simp [Program.R,Clean]

theorem clean_good {i : Bool} (fixed : Pinned P i) (x : X) (c : P.γ i → P.Ty) :
    Clean P ((good P i x).eval c) := by
  have old : good P i x = P.extend.term ((P.K i x).sub (P.U i)) :=
    P.extend.sub_term _ _
  have general {B : Type} (p : Pattern r B) (ρ : B → P.Ty) (none : ∀ y, ¬ occurs y (P.extend.term p)) :
      Clean P ((P.extend.term p).eval ρ) := by
    induction p with
    | hole y => exact (none y (by exact rfl)).elim
    | node s args ih =>
      simp only [Program.extend,Branching.Frames.term,sub,eval,Clean]
      exact ⟨by simp,fun j => ih j (fun y o => none y ⟨j,o⟩)⟩
  rw [old]
  apply general
  rw [← old]
  exact fixed x

/-- A live scheme with a pinned branch has literal result R at all
    instances, including those at which both patterns fail. -/
theorem pinned_result {i : Bool} (fixed : Pinned P i) {Q : X → P.Term H} {t : P.Term H}
    {syms : Roster S} {Γ : InvarGenT.Env} {inv : InvarGenT.Invariant}
    (live : Core.LiveType P syms Γ inv (P.tag Q) t) : t = P.result := by
  classical
  obtain ⟨ok,ret⟩ := (typed _ _ _ _ _ _).mp live
  obtain ⟨g,⟨θ,e⟩,c,f⟩ := example_of_ok P ok i
  have goal : g = P.introIndices i (P.useIndices i c) := funext fun x =>
    (f x).trans (eval_good P i x c)
  have eq := ret θ i _ ((funext e).symm.trans goal)
  cases t with
  | node s args =>
    have head := (Tree.node.inj eq).1
    subst s; rw [Program.result]; congr 1; funext j; exact nomatch j
  | hole y =>
    by_cases used : ∃ x, occurs y (Q x)
    · obtain ⟨x,h⟩ := used
      have goodx : Clean P ((Q x).eval θ) := by
        rw [← e,f]; exact clean_good P fixed _ _
      have yes := clean_variable P _ θ goodx h
      rw [eval] at eq
      exact (clean_result P (eq ▸ yes)).elim
    · let ρ := fun z => if z = y then P.arrow P.R P.R else θ z
      have same (x) : (Q x).eval ρ = g x := (congr_eval _ fun z h =>
        if_neg (show z ≠ y from fun a => used ⟨x,a ▸ h⟩)).trans (e _).symm
      have bad := ret ρ i _ ((funext same).trans goal)
      simp [ρ,eval,Program.arrow,Program.R] at bad

end JCA.Restricted
