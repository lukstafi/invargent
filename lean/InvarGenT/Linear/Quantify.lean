import InvarGenT.Linear.Project

namespace InvarGenT.Linear.Presburger.QF
open Indexed Symbolic

/-- Eliminate a block from right to left. -/
def someValues : List Name → QF → QF
  | [], p => p
  | x :: xs,p => (someValues xs p).project x

def allValues (xs : List Name) (p : QF) : QF := (p.neg.someValues xs).neg

private theorem write_cons (x : Name) (xs : List Name) (ρ τ : Val) :
    write (L := integers.language) (x :: xs) ρ τ =
      write (L := integers.language) xs (assign ρ x (τ x)) τ := by
  funext y
  by_cases m : y ∈ xs
  · rw [write_in _ _ (List.mem_cons_of_mem _ m),write_in _ _ m]
  · rw [write_out _ _ m]
    by_cases h : y = x <;> simp [write,m,assign,h]

theorem someValues_iff (xs : List Name) (p : QF) (ρ : Val) :
    (p.someValues xs).eval ρ ↔ ∃ τ, p.eval (write (L := integers.language) xs ρ τ) := by
  induction xs generalizing ρ with
  | nil =>
    have e (τ : Val) : write (L := integers.language) [] ρ τ = ρ := by
      funext y; simp [write]
    simp only [someValues,e]
    exact ⟨fun h => ⟨ρ,h⟩,fun ⟨_,h⟩ => h⟩
  | cons x xs ih =>
    rw [someValues,project_iff]
    constructor
    · rintro ⟨z,h⟩
      obtain ⟨τ,u⟩ := (ih _).mp h
      let σ := write (L := integers.language) xs (assign ρ x z) τ
      have outside : Outside (L := integers.language) (x :: xs) ρ σ := by
        intro y m
        simp at m
        simp [σ,write,assign,m.1,m.2]
      exact ⟨σ,by rw [outside.restore]; exact u⟩
    · rintro ⟨τ,u⟩
      rw [write_cons] at u
      exact ⟨τ x,(ih _).mpr ⟨τ,u⟩⟩

theorem allValues_iff (xs : List Name) (p : QF) (ρ : Val) :
    (p.allValues xs).eval ρ ↔ ∀ τ, p.eval (write (L := integers.language) xs ρ τ) := by
  simp only [allValues,eval_neg,someValues_iff,not_exists,Classical.not_not]

/-- Read a solution out of the first successful branch. The result
    only matters if this existential has a witness. -/
def choose (x : Name) (p : QF) (ρ : Val) : Int :=
  if p.unused x then ρ x else
  match (p.candidates x).find? (fun c => (c.branch x p).eval ρ) with
  | some c => c.numerator.eval ρ / c.denominator
  | none => 0

theorem choose_spec {x : Name} {p : QF} {ρ : Val} (h : (p.project x).eval ρ) :
    p.eval (assign ρ x (p.choose x ρ)) := by
  unfold choose
  rw [project] at h
  split
  · rename_i u
    rw [unused_eval u]
    simpa [u] using h
  · rename_i u
    rw [if_neg u] at h
    split
    · rename_i c e
      have yes := List.find?_some e
      obtain ⟨z,hz,ok⟩ := (c.branch_iff x ρ p).mp yes
      unfold Candidate.Exact at hz
      rw [hz,Int.mul_ediv_cancel_left _ (by have := c.positive; omega)]
      exact ok
    · rename_i e
      obtain ⟨c,m,ok⟩ := (eval_any ..).mp h
      exact False.elim ((List.find?_eq_none.mp e) c m ok)

/-- After projection, replay the choices from left to right. -/
def realize : List Name → QF → Val → Val
  | [],_,ρ => ρ
  | x :: xs,p,ρ => realize xs p (assign ρ x ((p.someValues xs).choose x ρ))

theorem realize_spec {xs : List Name} {p : QF} {ρ : Val} (h : (p.someValues xs).eval ρ) :
    p.eval (p.realize xs ρ) := by
  induction xs generalizing ρ with
  | nil => exact h
  | cons x xs ih =>
    rw [someValues] at h
    exact ih (choose_spec h)

theorem realize_out {xs : List Name} (p : QF) (ρ : Val) {y : Name} (m : y ∉ xs) :
    p.realize xs ρ y = ρ y := by
  induction xs generalizing ρ with
  | nil => rfl
  | cons x xs ih =>
    simp at m
    rw [realize,ih _ m.2]
    exact if_neg m.1

end InvarGenT.Linear.Presburger.QF
