import JCA.TwoVars.Force

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S : Type}

open Stacks StackLog
variable {Q A : Type} (M : List (Edge Q A)) (z : Config Q A)
    (P : Spec (Ink M) S) (hv : P.view = view M z)

include hv

variable [DecidableEq A]

omit hv [DecidableEq A] in
theorem parts {s t u : Data C} {P : Spec C S} (h : Picks P (.fork s t) u) :
    ∃ a b, u = .fork a b ∧ Picks P s a ∧ Picks P t b := by
  cases h with
  | fork l r => exact ⟨_,_,rfl,l,r⟩

omit [DecidableEq A] in
theorem terminal (i : Hue) {u} (h : Picks P (.leaf (.inr i)) u) :
    u = .fork (paint M i (record M z)) (endmark M) ∨ u = endmark M := by
  cases h with
  | leaf b => rw [hv]; cases b <;> simp [view]

theorem head {i : Hue} {s t u : Data (Ink M)} (log : Tape M i s)
    (h : Picks P s (.fork t u)) : Over M (fun j => j = i ∨ j = next i) t := by
  cases log with
  | stop i =>
    rcases terminal M z P hv i h with e | e
    · rw [(Data.fork.inj e).1,over_paint]; exact .inl rfl
    · cases e
  | cell i r _ _ =>
    cases h with
    | fork l _ => exact palette M z P hv i r l

theorem trace {i : Hue} {s : Data (Ink M)} (log : Tape M i s)
    {x : Config Q A} {u : Data (Ink M)}
    (pre : Picks P s (.fork (paint M i (record M x)) u))
    (post : Picks P s u) : Stacks.Run M x z := by
  induction log generalizing x u with
  | stop i =>
    rcases terminal M z P hv i pre with e | e
    · obtain rfl := record_inj M (paint_inj M (Data.fork.inj e).1)
      exact .refl _
    · cases e
  | @cell i r s step tail ih =>
    obtain ⟨l,v,rfl,a,b⟩ := parts post
    cases pre with
    | fork p q =>
      have first := force M z P hv i r p false ((over_paint ..).mpr rfl)
      have same := intersect M (unique i) (palette M z P hv i r a) (head M z P hv tail q)
      have last := force M z P hv i r a true same
      have h := StackLog.sound M z r
      rw [step,StackLog.Meaning] at h
      obtain ⟨y,w,move,f,g⟩ := h
      have eq : x = y := record_inj M ((paint_inj M first).trans f)
      subst y
      rw [g] at last
      rw [last] at q
      exact .cons move (ih q b)

end JCA.TwoVars
