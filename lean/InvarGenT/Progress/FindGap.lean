import InvarGenT.Progress.Samples
import InvarGenT.Progress.BandsSafety
import InvarGenT.Progress.Missing

namespace InvarGenT.Progress.Envelope
open Indexed

def diagnose (t b : Int) :=
  (rows t b (.var 7)).verdict [packet] [] 8

def observe (t b : Int) : Screen.Verdict → Option (Option (Int × Outcome Mark))
  | .covered => some none
  | .unknown => none
  | .missed _ ρ => some (some (ρ 7,answer t b (ρ 7)))

def diagnostic (t b : Int) := observe t b (diagnose t b)

theorem conclusive (t b : Int) : diagnose t b ≠ .unknown := by
  apply Screen.Cases.conclusive
  intro d m _
  obtain rfl := List.mem_singleton.mp m
  exact ⟨rfl,rfl⟩

theorem covered (t b : Int) :
    diagnose t b = .covered ↔ b ≤ max 1 t := by
  rw [diagnose,Screen.Cases.covered_iff,sharp]

/-- Replay the solver's hidden integer through the linked job, using
    the actual dispatch bound instead of a hand-picked failing input. -/
theorem replay_found {t b : Int} {d ρ} (h : diagnose t b = .missed d ρ) :
    ρ 7 ≤ 0 ∧ run t b (ρ 7) = .unmatched := by
  obtain ⟨m,_,guard,_⟩ := Screen.Cases.not_accepted h
  obtain rfl := List.mem_singleton.mp m
  let M := engine t b
  let input' := input (ρ 7)
  let fn := M.recursive input' 1 (only t b).body.erase
  let saved := Address.child fn
  let e : Fin 2 → Expr := fun i =>
    (if i.val = 0 then Code.var 10 [] else Code.var 11 []).erase
  have registered : ∀ a ∈ [packet], (dict t b).scope.ctor a.ctor := by
    intro a member
    obtain rfl := List.mem_singleton.mp member
    rfl
  have skipped := (Screen.Cases.witnessed (mem t b) registered h .single
    (invariant [8]) noExternals).2.2 fn saved e rfl 2 (Nat.le_refl 2)
  exact ⟨guard _ (.head _),skipped⟩

private theorem observed (t b : Int) (v : Screen.Verdict)
    (done : v ≠ .unknown) (yes : v = .covered ↔ b ≤ max 1 t)
    (hit : ∀ d ρ, v = .missed d ρ → ρ 7 ≤ 0 ∧ run t b (ρ 7) = .unmatched) :
    max 1 t < b ↔ ∃ x, x ≤ 0 ∧ observe t b v = some (some (x,.unmatched)) := by
  cases v with
  | unknown => exact (done rfl).elim
  | covered =>
    have := yes.mp rfl
    simp [observe,this]
  | missed d ρ =>
    obtain ⟨ok,stuck⟩ := hit d ρ rfl
    refine ⟨fun _ => ⟨ρ 7,ok,?_⟩,fun _ => Int.lt_of_not_ge (fun h => ?_)⟩
    · rw [observe,answer,stuck]
      rfl
    · cases yes.mpr h

theorem gap_iff (t b : Int) :
    max 1 t < b ↔ ∃ x, x ≤ 0 ∧ diagnostic t b = some (some (x,.unmatched)) :=
  observed t b (diagnose t b) (conclusive t b) (covered ..) (fun _ _ => replay_found)

theorem diagnostics :
    diagnostic (-2) 1 = some none ∧
    diagnostic (-2) 2 = some (some (-3,.unmatched)) ∧
    diagnostic 3 4 = some (some (0,.unmatched)) := by decide

/-- The missing Cons row needs a list tail. A one-block diagnostic
    declines it, although the independent list proof realizes the tail. -/
theorem non_scalar : Missing.rows.verdict Append.signature [0] 0 = .unknown := by rfl

end InvarGenT.Progress.Envelope
