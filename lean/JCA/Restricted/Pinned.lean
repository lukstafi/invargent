import JCA.Restricted.Search

namespace JCA.Restricted
open Programs Pattern

variable {S X H Y : Type} {r : S → Nat} (P : Program r X)

def Enough (mask : X → P.Term H) :=
  ∀ (Y : Type) (Q : X → P.Term Y), Accept P Q →
    ∃ (Z : Type) (Q' : X → P.Term Z), Accept P Q' ∧
      ∃ R ∈ Maximal.prunings (tuple P.xs mask), inst R = inst (tuple P.xs Q')

def Exhaustive (mask : X → P.Term H) :=
  ∀ (Y : Type) (Q : X → P.Term Y), Accept P Q →
    ∃ R ∈ Maximal.prunings (tuple P.xs mask), inst R = inst (tuple P.xs Q)

theorem exhaustive_enough {mask : X → P.Term H} (h : Exhaustive P mask) : Enough P mask :=
  fun Y Q a => ⟨Y,Q,a,h Y Q a⟩

/-- The composite Kᵢ(Uᵢ) fixes every coordinate. Kᵢ alone may
    introduce sharing and the other arm is unrestricted. -/
def Pinned (i : Bool) := ∀ x y, ¬ occurs y (good P i x)

def pinned (i : Bool) := P.xs.items.all fun x => (good P i x).vars.isEmpty

theorem pinned_iff (i : Bool) : pinned P i = true ↔ Pinned P i := by
  simp only [pinned,List.all_eq_true,P.xs.complete,forall_const,Pinned,
    ← mem_vars,List.isEmpty_iff]
  constructor
  · intro h x y
    rw [h]; simp
  · exact fun h x => List.eq_nil_iff_forall_not_mem.mpr (h x)

theorem exhaustive {i : Bool} (fixed : Pinned P i) : Exhaustive P (good P i) := by
  intro Y Q ok
  obtain ⟨g,⟨θ,e⟩,c,f⟩ := example_of_ok P ok i
  apply Maximal.prune_complete P.alphabet
  rintro u ⟨ρ,h⟩
  refine ⟨θ,?_⟩
  intro j
  let x := P.xs.items.get j
  exact (h j).trans ((congr_eval (good P i x)
    (fun y occ => (fixed x y occ).elim)).trans ((f x).symm.trans (e x)))

variable [DecidableEq S] [DecidableEq X] [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)]

theorem solve_iff (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    {mask : X → P.Term H} (h : Enough P mask) :
    (search P mask).isSome = true ↔ Core.Inhabits P syms Γ inv := by
  rw [← exists_iff]
  constructor
  · intro e
    obtain ⟨Q,t⟩ := Option.isSome_iff_exists.mp e
    exact ⟨Nat,Q,(check_iff P Q).mp (List.find?_some t)⟩
  · rintro ⟨Y,Q,a⟩
    obtain ⟨Z,Q',b,R,m,eq⟩ := h Y Q a
    exact search_complete P b m eq

theorem pinned_solve (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    {i : Bool} (h : pinned P i = true) :
    (search P (good P i)).isSome = true ↔ Core.Inhabits P syms Γ inv :=
  solve_iff P syms Γ inv (exhaustive_enough P (exhaustive P ((pinned_iff P i).mp h)))

end JCA.Restricted
