import JCA.TwoVars.ShortLeanRules
import JCA.Stacks.Path

namespace JCA.TwoVars.ShortLean
open Chains TwoRigid Stacks

variable {C S : Type}

/-- Orient each displayed ground hypothesis from left to right.
    Rewriting is allowed at every position. -/
inductive Rewrite (E : List (Hyp (Symbol C S))) : Raw C S → Raw C S → Prop
  | rule (e : Hyp (Symbol C S)) : e ∈ E → Rewrite E e.1 e.2
  | left {s t} (u) : Rewrite E s t → Rewrite E (.fork s u) (.fork t u)
  | right {s t} (u) : Rewrite E s t → Rewrite E (.fork u s) (.fork u t)

def forks : Data C → Nat
  | .leaf _ => 0
  | .fork l r => forks l + forks r + 1

variable (P : Spec C S)

/-- Each port prepays the forks in its image. Each oriented rewrite
    then subtracts exactly one, independent of the rewritten position. -/
def fuel (side : Bool) : Raw C S → Nat
  | .leaf (.emit b c) => if side then forks (P.view b c) + 1 else 1
  | .leaf (.test false _) => if side then 1 else 0
  | .leaf _ => 0
  | .fork l r => fuel side l + fuel side r + 1

theorem fuel_dst (side b : Bool) (t : Data C) : fuel P side (dst b t) = forks t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change fuel P side (dst b l) + fuel P side (dst b r) + 1 = _
    rw [ih,jh,forks]

variable {side : Bool} {s t : Raw C S} {n : Nat}

theorem decrease (h : Rewrite (rules P side) s t) :
    fuel P side s = fuel P side t + 1 := by
  induction h with
  | rule e m =>
    cases side with
    | false =>
      obtain ⟨c,b,rfl⟩ := (left_rules P e).mp m
      rfl
    | true =>
      rcases (right_rules P e).mp m with ⟨c,rfl|⟨b,rfl⟩⟩|⟨a,b,rfl⟩
      · rfl
      · exact congrArg Nat.succ (fuel_dst P true false (P.view b c)).symm
      · rfl
  | left _ _ ih | right _ _ ih => simp only [fuel,ih]; omega

theorem elapsed (p : Path (Rewrite (rules P side)) n s t) :
    fuel P side s = fuel P side t + n := by
  induction p with
  | refl => rfl
  | cons h _ ih => rw [decrease P h,ih,Nat.add_assoc]

theorem terminating (side : Bool) : WellFounded (fun t s => Rewrite (rules P side) s t) := by
  apply WellFounded.intro
  intro s
  generalize hx : fuel P side s = n
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    refine Acc.intro _ ?_
    intro t h
    exact ih (fuel P side t) (by rw [← hx,decrease P h]; omega) t rfl

theorem equates (p : Path (Rewrite (rules P side)) n s t) : Equates (rules P side) s t := by
  have one {x y : Raw C S} (h : Rewrite (rules P side) x y) : Equates (rules P side) x y := by
    induction h with
    | rule e m => exact .hyp e m
    | left _ _ ih => exact .fork ih (.refl _)
    | right _ _ ih => exact .fork (.refl _) ih
  induction p with
  | refl => exact .refl _
  | cons h _ ih => exact .trans (one h) ih

end JCA.TwoVars.ShortLean
