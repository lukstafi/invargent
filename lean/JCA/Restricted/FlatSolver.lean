import JCA.Restricted.Decorate

namespace JCA.Restricted.Flat
open Programs Pattern

variable {S X Y H B : Type} {r : S → Nat} (P : Program r X)

variable (syms : Roster S) [DecidableEq S] [DecidableEq X]
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

local instance (Y : Bool → Type) [∀ i, DecidableEq (Y i)] : DecidableEq (Sigma Y) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  by_cases e : i = j
  · subst j
    exact if f : x = y then isTrue (f ▸ rfl) else isFalse (fun h => f (by cases h; rfl))
  · exact isFalse (fun h => e (congrArg Sigma.fst h))

/-- Unify shapes once, then search exactly below the resulting bounds.
    A candidate must still pass both original universal tests. -/
def solve : Option (X → P.Term Nat) :=
  match Decision.unify (equations P) with
  | none => none
  | some μ =>
    ((pools P syms (fun x => μ (.inl x))).map (unroll P.xs)).find? (check P)

theorem accepted {Q} (h : solve P syms = some Q) : Accept P Q := by
  unfold solve at h
  split at h
  · contradiction
  · exact (check_iff _ _).mp (List.find?_some h)

theorem complete (flat : Tests P) {Q : X → P.Term H} (ok : Accept P Q) :
    (solve P syms).isSome = true := by
  obtain ⟨θ,sat,eq⟩ := equation_sat P flat ok
  rw [solve]
  cases h : Decision.unify (equations P) with
  | none =>
    have yes := (Decision.unify_iff P.R _).mpr ⟨θ,sat⟩
    rw [h] at yes
    contradiction
  | some μ =>
    have m := Decision.unify_mgu h
    obtain ⟨ρ,e⟩ := (m.instances θ).mp sat
    have instM : inst (fun x => μ (.inl x)) (fun x => outline P (Q x)) :=
      ⟨ρ,fun x => (eq x).symm.trans (e _)⟩
    obtain ⟨V,v,R,r,same⟩ := enough P syms flat ok (common _ m.unifies) instM
    have yes := (check_iff P (unroll P.xs V)).mpr
      (accept_eq P (by rw [tuple_unroll,same]) r)
    dsimp only
    cases e : List.find? _ _ with
    | some => rfl
    | none => exact (List.find?_eq_none.mp e _ (List.mem_map.mpr ⟨_,v,rfl⟩) yes).elim

theorem solve_iff (flat : Tests P) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (solve P syms).isSome = true ↔ Core.Inhabits P syms Γ inv := by
  rw [← exists_iff]
  constructor
  · intro h
    obtain ⟨Q,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,Q,accepted P syms e⟩
  · rintro ⟨_,Q,ok⟩
    exact complete P syms flat ok

theorem sound {Q} (h : solve P syms = some Q)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P syms Γ inv (P.tag Q) P.result :=
  (accepts_iff P syms Γ inv Q).mp (accepted P syms h)

end JCA.Restricted.Flat
