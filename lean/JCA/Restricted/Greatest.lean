import JCA.Restricted.Ground

namespace JCA.Restricted
open Programs Pattern
variable {S X : Type} {r : S → Nat} (P : Program r X)

def Principal (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    {H : Type} (Q : X → P.Term H) :=
  Core.LiveType P syms Γ inv (P.tag Q) P.result ∧
  ∀ (Y : Type) (p : P.Term Y), Core.Sound P syms Γ inv p → Core.Live P syms p →
    ∀ θ, ∃ ρ, p.eval θ = (Core.function P (P.tag Q) P.result).eval ρ

def Greatest {H : Type} (Q : X → P.Term H) :=
  Accept P Q ∧ ∀ (Y : Type) (R : X → P.Term Y), Accept P R → ∀ g, inst R g → inst Q g

theorem greatest_iff (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    {H : Type} {Q : X → P.Term H} {i : Bool} (fixed : Pinned P i) :
    Greatest P Q ↔ Principal P syms Γ inv Q := by
  rw [Greatest,Principal,accepts_iff P syms Γ inv]
  apply and_congr_right
  intro _
  constructor
  · intro h Y p sound live θ
    obtain ⟨s,t,rfl⟩ := Core.decompose _ _ sound
    have l := (Core.live_iff _ _ _ _ _ _).mp ⟨sound,live⟩
    obtain ⟨R,rfl⟩ := Core.domain _ _ l
    obtain ⟨ρ,e⟩ := h Y R ((typed _ _ _ _ _ _).mp l).1 _ ⟨θ,fun _ => rfl⟩
    refine ⟨ρ,?_⟩
    rw [Core.eval_function,Core.eval_function,Program.tag_eval,Program.tag_eval,funext e,
      pinned_result P fixed l]
    simp
  · rintro h Y R ok g ⟨θ,e⟩
    have live := (accepts_iff P syms Γ inv _).mp ok
    obtain ⟨sound,l⟩ := (Core.live_iff _ _ _ _ _ _).mpr live
    obtain ⟨ρ,eq⟩ := h _ _ sound l θ
    rw [Core.eval_function,Core.eval_function,Program.tag_eval,Program.tag_eval] at eq
    have arg := congrFun (eq_of_heq (Tree.node.inj eq).2) ⟨0,by simp [Program.rank]⟩
    refine ⟨ρ,?_⟩
    exact congrFun ((funext e).trans (P.T_inj.mp arg))

variable [DecidableEq S] [DecidableEq X] [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)] {Y : Type}

def solutions (mask : X → P.Term Y) :=
  ((Maximal.prunings (tuple P.xs mask)).map (unroll P.xs)).filter (check P)

theorem sound {mask : X → P.Term Y} {Q} (h : Q ∈ solutions P mask) : Accept P Q :=
  (check_iff _ _).mp (List.mem_filter.mp h).2

theorem complete {mask : X → P.Term Y} (all : Exhaustive P mask)
    {H : Type} {Q : X → P.Term H} (h : Accept P Q) :
    ∃ R ∈ solutions P mask, inst R = inst Q := by
  obtain ⟨R,m,eq⟩ := all H Q h
  have a := accept_eq P (R := unroll P.xs R) (by rw [tuple_unroll,eq]) h
  refine ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨R,m,rfl⟩,(check_iff _ _).mpr a⟩,?_⟩
  funext g
  apply propext
  have via {B : Type} (T : X → P.Term B) :
      inst T g ↔ inst (tuple P.xs T) (fun j => g (P.xs.items.get j)) :=
    ⟨fun ⟨θ,e⟩ => ⟨θ,fun _ => e _⟩,
     fun ⟨θ,e⟩ => ⟨θ,fun x => by simpa only [tuple,Roster.at_key] using e (P.xs.key x)⟩⟩
  rw [via,via Q,tuple_unroll,eq]

def greatest (mask : X → P.Term Y) :=
  let choices := solutions P mask
  choices.find? fun Q => choices.all fun R =>
    Maximal.covers P.R (tuple P.xs Q) (tuple P.xs R)

theorem greatest_spec {mask : X → P.Term Y} (all : Exhaustive P mask)
    {Q} (h : greatest P mask = some Q) : Greatest P Q := by
  refine ⟨sound P (List.mem_of_find?_eq_some h),?_⟩
  intro H R ok g instR
  obtain ⟨T,m,e⟩ := complete P all ok
  have test := List.find?_some h
  exact (covers P.alphabet P.xs T Q).mp
    (List.all_eq_true.mp test _ m) g (e.symm ▸ instR)

theorem greatest_exists {mask : X → P.Term Y} (all : Exhaustive P mask) :
    (greatest P mask).isSome = true ↔ ∃ (H : Type) (Q : X → P.Term H), Greatest P Q := by
  constructor
  · intro h
    obtain ⟨Q,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,Q,greatest_spec P all e⟩
  · rintro ⟨H,Q,a,top⟩
    obtain ⟨R,m,e⟩ := complete P all a
    cases eq : greatest P mask with
    | some => rfl
    | none =>
      apply (List.find?_eq_none.mp eq R m).elim
      exact List.all_eq_true.mpr fun T mem =>
        (covers P.alphabet _ _ _).mpr fun g h => e.symm ▸ top _ T (sound _ mem) g h

theorem principal_iff (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    {i : Bool} (fixed : Pinned P i) :
    (greatest P (good P i)).isSome = true ↔
      ∃ (H : Type) (Q : X → P.Term H), Principal P syms Γ inv Q := by
  rw [greatest_exists P (exhaustive P fixed)]
  exact exists_congr fun _ => exists_congr fun _ => greatest_iff P syms Γ inv fixed

end JCA.Restricted
