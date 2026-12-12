import JCA.OneRigidVar.Universal

/- Test a goal at one state, without expanding a witness for that state.
   The same transition table handles the input tree and both goal terms. -/
namespace JCA.OneRigidVar
open Chains RigidBits.Congruence

variable {C A : Type}

abbrev Step (C A : Type) := C ⊕ (Option A × Option A) → Option A

def run (δ : Step C A) (k : Option A) : Term C Unit → Option A
  | .leaf (.inl c) => δ (.inl c)
  | .leaf (.inr _) => k
  | .fork l r => δ (.inr (run δ k l,run δ k r))

def inspect [DecidableEq A] (x y : Option A) (outside : Unit → Bool) : Bool :=
  match x, y with
  | some a, some b => decide (a = b)
  | none, none => outside ()
  | _, _ => false

/-- For two outside values, descend past matching forks. At a variable
    only another variable can match. -/
def test [DecidableEq A] (δ : Step C A) (k : Option A) (p q : Term C Unit) : Bool :=
  inspect (run δ k p) (run δ k q) fun _ =>
    match p, q with
    | .leaf (.inr _), .leaf (.inr _) => true
    | .fork l r, .fork v w => test δ k l v && test δ k r w
    | _, _ => false
termination_by structural p

variable [DecidableEq C] (H : List (Hyp C)) (E : List (Data C))

/-- Share the saturated table across all lookups. -/
def transition : Step C (State H E) :=
  let T := classes H E
  let xs := (support H E).attach
  fun f => (xs.find? fun p => decide (form H E T p.val = f)).map
    fun p => T (code H E p.val p.property)

theorem run_eq (t : Data C) (p : Term C Unit) :
    run (transition H E) (eval H E t) p = eval H E (inst t p) := by
  induction p with
  | leaf c => cases c <;> rfl
  | fork l r ih jh => rw [run,ih,jh]; rfl

theorem inspect_iff {x y : Data C} (next : Unit → Bool)
    (free : eval H E x = none → eval H E y = none → (next () ↔ Equates H x y)) :
    inspect (eval H E x) (eval H E y) next ↔ Equates H x y := by
  cases a : eval H E x <;> cases b : eval H E y
  · exact free a b
  · exact ⟨by simp [inspect],fun h => by
      have e := respects H E h; rw [a,b] at e; contradiction⟩
  · exact ⟨by simp [inspect],fun h => by
      have e := respects H E h; rw [a,b] at e; contradiction⟩
  · simp only [inspect,decide_eq_true_eq]
    constructor
    · rintro rfl
      exact inside H E a b
    · intro h
      exact Option.some.inj (a.symm.trans ((respects H E h).trans b))

theorem test_iff {b : Data C} (t : Data C) {p q : Term C Unit}
    (m : inst b p ∈ support H E) (n : inst b q ∈ support H E) :
    test (transition H E) (eval H E t) p q ↔ Equates H (inst t p) (inst t q) := by
  rw [test.eq_def,run_eq,run_eq]
  apply inspect_iff
  intro x y
  cases p with
  | leaf i =>
    cases i with
    | inl =>
      simp only [inst,value] at m x
      rw [eval_id H E _ m] at x
      contradiction
    | inr =>
      cases q with
      | leaf j =>
        cases j with
        | inl =>
          simp only [inst,value] at n y
          rw [eval_id H E _ n] at y
          contradiction
        | inr => exact ⟨fun _ => .refl _,fun _ => rfl⟩
      | fork v w =>
        have z := strict H E (t := t) x ((activity H E x n).mpr y)
        exact ⟨by simp,fun h => (Nat.ne_of_lt z (weight_eq H E h)).elim⟩
  | fork l r =>
    cases q with
    | leaf j =>
      cases j with
      | inl =>
        simp only [inst,value] at n y
        rw [eval_id H E _ n] at y
        contradiction
      | inr =>
        have z := strict H E (t := t) y ((activity H E y m).mpr x)
        exact ⟨by simp,fun h => (Nat.ne_of_lt z (weight_eq H E h).symm).elim⟩
    | fork v w =>
      obtain ⟨ml,mr⟩ := closed H E (inst b l) (inst b r) m
      obtain ⟨nv,nw⟩ := closed H E (inst b v) (inst b w) n
      simp only [Bool.and_eq_true,test_iff t ml nv,test_iff t mr nw]
      refine ⟨fun h => .fork h.1 h.2,fun h => ?_⟩
      have e := root H E h x
      change Root H (.fork (inst t l) (inst t r)) (.fork (inst t v) (inst t w)) at e
      cases e with
      | fork a b => exact ⟨a,b⟩
termination_by structural p

end JCA.OneRigidVar
