import JCA.Programs.Typing
import JCA.Programs.Chains

namespace JCA.Programs.Core
open Pattern InvarGenT

noncomputable section
variable {S X H : Type} {r : S → Nat} (P : Program r X) (symbols : Roster S)

def function (s t : P.Term H) : P.Term H :=
  .node .arrow (fun j => if j.val = 0 then s else t)

@[simp] theorem eval_function (s t : P.Term H) (θ : H → P.Ty) :
    (function P s t).eval θ = P.arrow (s.eval θ) (t.eval θ) := by
  rw [function,eval,Program.arrow]
  congr 1; funext j; split <;> rfl

def Sound (Γ : Env) (inv : Invariant) (p : P.Term H) :=
  ∀ θ, Typed inv false Γ (expr P symbols) (encode P symbols (p.eval θ))

def Live (p : P.Term H) :=
  ∀ i, ∃ θ s t Δ, p.eval θ = P.arrow s t ∧ (pat P symbols i).Binds (encode P symbols s) Δ

def Inhabits (Γ : Env) (inv : Invariant) :=
  ∃ (H : Type) (p : P.Term H), Sound P symbols Γ inv p ∧ Live P symbols p

theorem arrow_root {s : Symbol S} {args : Fin (P.rank s) → P.Ty} {Γ : Env} {inv : Invariant}
    (h : Typed inv false Γ (expr P symbols) (encode P symbols (.node s args))) :
    s = .arrow := by
  rw [expr,encode] at h
  cases s with
  | arrow => rfl
  | tag | field | result | original => simp [head] at h; cases h

theorem decompose {Γ : Env} {inv : Invariant} {p : P.Term H}
    (h : Sound P symbols Γ inv p) : ∃ s t, p = function P s t := by
  cases p with
  | hole x =>
    have bad := h (fun _ => P.R)
    have no := arrow_root P symbols (s := .result) (args := fun i => nomatch i) bad
    cases no
  | node s args =>
    have hs := arrow_root P symbols (h (fun _ => P.R))
    subst s
    refine ⟨args ⟨0,by simp [Program.rank]⟩,args ⟨1,by simp [Program.rank]⟩,?_⟩
    rw [function]
    congr 1; funext i
    have lt : i.val < 2 := i.isLt
    split
    · exact congrArg args (Fin.ext (by assumption))
    · exact congrArg args (Fin.ext (by simp; omega))

theorem live_iff (Γ : Env) (inv : Invariant) (s t : P.Term H) :
    Sound P symbols Γ inv (function P s t) ∧ Live P symbols (function P s t) ↔
    LiveType P symbols Γ inv s t := by
  simp only [Sound,Live,LiveType,eval_function]
  apply and_congr_right
  intro _
  constructor
  · intro live i
    obtain ⟨θ,a,b,Δ,eq,bind⟩ := live i
    have same : s.eval θ = a := congrFun (eq_of_heq (Tree.node.inj eq).2)
      ⟨0,by simp [Program.rank]⟩
    exact ⟨θ,Δ,by rwa [same]⟩
  · intro live i
    obtain ⟨θ,Δ,bind⟩ := live i
    exact ⟨θ,_,_,Δ,rfl,bind⟩

variable {P} {D C : Bool → Constraint r X}

/-- The solution of the four raw constraints is equivalent to a
    single type pattern whose every substitution can be typed in
    the earlier InvarGenT rules, with a binding witness for each arm. -/
theorem typing (A : Compiles P D C) (Γ : Env) (inv : Invariant) :
    Inhabits P symbols Γ inv ↔ P.Typable := by
  rw [A.translation,answers_are_patterns false P.xs.complete]
  constructor
  · rintro ⟨_,p,h,live⟩
    obtain ⟨s,t,rfl⟩ := decompose _ _ h
    have l := (live_iff _ _ _ _ _ _).mp ⟨h,live⟩
    obtain ⟨Q,rfl⟩ := domain _ _ l
    exact ⟨_,Q,((exact_type symbols A _ _ Q t).mp l).1⟩
  · rintro ⟨H,Q,answer⟩
    exact ⟨H,_,(live_iff _ _ _ _ _ _).mpr ((fixed_result symbols A Γ inv Q).mpr answer)⟩

def binary : Roster Bool :=
  ⟨[false,true],by intro i; cases i <;> simp,by simp⟩

variable {I C₀ : Type} [DecidableEq I] [DecidableEq C₀] (M : Chains.System I C₀ X)

theorem reduction (Γ : Env) (inv : Invariant) :
    Inhabits (declarations M.compile).program binary Γ inv ↔ ∃ d, M.Solves d :=
  (typing binary (declarations M.compile).compiles Γ inv).trans (Programs.reduction M)

end
end JCA.Programs.Core
