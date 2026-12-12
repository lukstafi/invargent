import JCA.Restricted.Check

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat}

def lookup [DecidableEq X] (xs : Roster X) (x : X) : xs.Id :=
  ⟨xs.items.idxOf x,List.idxOf_lt_length (xs.complete x)⟩

theorem lookup_key [DecidableEq X] (xs : Roster X) (x : X) :
    lookup xs x = xs.key x := by
  apply xs.index_inj
  rw [xs.at_key]
  have recov (ys : List X) (ok : x ∈ ys) :
      ys.get ⟨ys.idxOf x,List.idxOf_lt_length ok⟩ = x := by
    induction ys with
    | nil => cases ok
    | cons y ys ih =>
      by_cases eq : y = x
      · subst y; simp
      · have ne : (y == x) = false := by simpa using eq
        simpa [List.idxOf_cons,ne] using ih ((List.mem_cons.mp ok).resolve_left (Ne.symm eq))
  exact recov _ (xs.complete x)

def unroll [DecidableEq X] (xs : Roster X)
    (Q : xs.Id → Pattern r H) (x : X) := Q (lookup xs x)

@[simp] theorem unroll_tuple [DecidableEq X] (xs : Roster X) (Q : X → Pattern r H) :
    unroll xs (tuple xs Q) = Q := by
  funext x; simp only [unroll,tuple,lookup_key,Roster.at_key,Roster.key_at]

@[simp] theorem tuple_unroll [DecidableEq X] (xs : Roster X)
    (Q : xs.Id → Pattern r H) : tuple xs (unroll xs Q) = Q := by
  funext x; simp only [unroll,tuple,lookup_key,Roster.at_key,Roster.key_at]

variable (P : Program r X)

theorem accept_eq {Y : Type} {Q : X → P.Term H} {R : X → P.Term Y}
    (eq : inst (tuple P.xs Q) = inst (tuple P.xs R)) (ok : Accept P Q) : Accept P R := by
  have same : inst Q = inst R := by
    funext g
    apply propext
    constructor
    · rintro ⟨θ,e⟩
      obtain ⟨ρ,h⟩ := (show inst (tuple P.xs R) (fun j => g (P.xs.items.get j))
        by rw [← eq]; exact ⟨θ,fun j => e _⟩)
      exact ⟨ρ,fun x => by simpa only [tuple,Roster.at_key] using h (P.xs.key x)⟩
    · rintro ⟨θ,e⟩
      obtain ⟨ρ,h⟩ := (show inst (tuple P.xs Q) (fun j => g (P.xs.items.get j))
        by rw [eq]; exact ⟨θ,fun j => e _⟩)
      exact ⟨ρ,fun x => by simpa only [tuple,Roster.at_key] using h (P.xs.key x)⟩
  unfold Accept Row
  rw [← same]
  exact ok

variable [DecidableEq S] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def check [DecidableEq H] (Q : X → P.Term H) :=
  checkRow P Q false && checkRow P Q true

theorem check_iff [DecidableEq H] (Q : X → P.Term H) : check P Q = true ↔ Accept P Q := by
  simp only [check,Bool.and_eq_true,checkRow_iff,Accept,Bool.forall_bool]

variable [DecidableEq X]

def search (mask : X → P.Term H) : Option (X → P.Term Nat) :=
  ((Maximal.prunings (tuple P.xs mask)).map (unroll P.xs)).find? (check P)

omit [DecidableEq X] in
theorem check_live (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    [DecidableEq H] (Q : X → P.Term H) :
    check P Q = true ↔ Core.LiveType P syms Γ inv (P.tag Q) P.result :=
  (check_iff _ _).trans (accepts_iff _ _ _ _ _)

theorem search_sound (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    {mask : X → P.Term H} {Q} (h : search P mask = some Q) :
    Core.LiveType P syms Γ inv (P.tag Q) P.result :=
  (check_live _ _ _ _ _).mp (List.find?_some h)

theorem search_complete {mask : X → P.Term H} {Y : Type} {Q : X → P.Term Y}
    (ok : Accept P Q) {R} (mem : R ∈ Maximal.prunings (tuple P.xs mask))
    (eq : inst R = inst (tuple P.xs Q)) : (search P mask).isSome = true := by
  have yes := (check_iff P (unroll P.xs R)).mpr
    (accept_eq P (by rw [tuple_unroll,eq]) ok)
  cases h : search P mask with
  | some => rfl
  | none =>
    exact (List.find?_eq_none.mp h _ (List.mem_map.mpr ⟨R,mem,rfl⟩) yes).elim

end JCA.Restricted
