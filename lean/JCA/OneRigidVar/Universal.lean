import JCA.OneRigidVar.Outside

/- A univariate equation solved once outside the table holds for all
   assignments. The variable may occur any number of times on either side. -/
namespace JCA.OneRigidVar
open Chains RigidBits.Congruence

variable {C : Type}

abbrev inst (t : Data C) (p : Term C Unit) := value (fun _ => t) p

def occurs : Term C Unit → Bool
  | .leaf (.inl _) => false
  | .leaf (.inr _) => true
  | .fork l r => occurs l || occurs r

theorem fixed (t b : Data C) (p : Term C Unit) (h : occurs p = false) :
    inst t p = inst b p := by
  induction p with
  | leaf c => cases c <;> first | rfl | contradiction
  | fork l r ih jh =>
    simp only [occurs,Bool.or_eq_false_iff] at h
    change Data.fork (inst t l) (inst t r) = .fork (inst b l) (inst b r)
    rw [ih h.1,jh h.2]

variable (H : List (Hyp C))

theorem replace {t u : Data C} (e : Equates H t u) (p : Term C Unit) :
    Equates H (inst t p) (inst u p) := by
  induction p with
  | leaf c =>
    cases c with
    | inl => exact .refl _
    | inr => exact e
  | fork l r ih jh => exact .fork ih jh

theorem replace_equation {t u : Data C} (e : Equates H t u) (p q : Term C Unit) :
    Equates H (inst t p) (inst t q) ↔ Equates H (inst u p) (inst u q) :=
  ⟨fun h => .trans (.symm (replace H e p)) (.trans h (replace H e q)),
   fun h => .trans (replace H e p) (.trans h (.symm (replace H e q)))⟩

variable [DecidableEq C] (E : List (Data C)) {t b : Data C}

/-- An occurrence of an outside argument prevents every fork on
    its path to the root from entering a table class. -/
theorem grows (out : eval H E t = none) {p : Term C Unit} (active : occurs p = true) :
    eval H E (inst t p) = none ∧ weight H E t ≤ weight H E (inst t p) := by
  induction p with
  | leaf c =>
    cases c with
    | inl => contradiction
    | inr => exact ⟨out,Nat.le_refl _⟩
  | fork l r ih jh =>
    change eval H E (.fork (inst t l) (inst t r)) = none ∧
      weight H E t ≤ weight H E (.fork (inst t l) (inst t r))
    rcases Bool.or_eq_true_iff.mp active with a|a
    · obtain ⟨o,w⟩ := ih a
      have h := outside_fork H E (r := inst t r) (.inl o)
      refine ⟨h,?_⟩
      rw [weight,if_pos h]
      omega
    · obtain ⟨o,w⟩ := jh a
      have h := outside_fork H E (l := inst t l) (.inr o)
      refine ⟨h,?_⟩
      rw [weight,if_pos h]
      omega

theorem strict (out : eval H E t = none) {l r : Term C Unit}
    (active : occurs (.fork l r) = true) :
    weight H E t < weight H E (inst t (.fork l r)) := by
  have h : eval H E (.fork (inst t l) (inst t r)) = none := (grows H E out active).1
  change weight H E t < weight H E (.fork (inst t l) (inst t r))
  rw [weight,if_pos h]
  rcases Bool.or_eq_true_iff.mp active with a|a <;>
    have w := (grows H E out a).2 <;> omega

theorem activity (out : eval H E t = none) {p : Term C Unit}
    (m : inst b p ∈ support H E) :
    occurs p = true ↔ eval H E (inst t p) = none := by
  refine ⟨fun a => (grows H E out a).1, fun e => ?_⟩
  cases a : occurs p with
  | true => rfl
  | false =>
    rw [fixed t b p a,eval_id H E _ m] at e
    contradiction

/-- A single outside solution suffices for universal validity. The support
    need only contain the two sides instantiated at one fixed argument. -/
theorem universal (out : eval H E t = none) {p q : Term C Unit}
    (m : inst b p ∈ support H E) (n : inst b q ∈ support H E)
    (e : Equates H (inst t p) (inst t q)) (u : Data C) :
    Equates H (inst u p) (inst u q) := by
  have same : occurs p = true ↔ occurs q = true := by
    rw [activity H E out m,activity H E out n,respects H E e]
  by_cases a : occurs p = true
  case neg =>
    have f := Bool.eq_false_iff.mpr a
    have g := Bool.eq_false_iff.mpr (mt same.mpr a)
    rw [fixed u t p f,fixed u t q g]
    exact e
  have c := same.mp a
  cases p with
  | leaf i =>
    cases i with
    | inl => contradiction
    | inr =>
      cases q with
      | leaf j => cases j <;> first | contradiction | exact .refl _
      | fork => exact (Nat.ne_of_lt (strict H E out c) (weight_eq H E e)).elim
  | fork l r =>
    cases q with
    | leaf j =>
      cases j with
      | inl => contradiction
      | inr => exact (Nat.ne_of_lt (strict H E out a) (weight_eq H E e).symm).elim
    | fork v w =>
      obtain ⟨ml,mr⟩ := closed H E (inst b l) (inst b r) m
      obtain ⟨nv,nw⟩ := closed H E (inst b v) (inst b w) n
      have h := root H E e ((grows H E out a).1)
      change Root H (.fork (inst t l) (inst t r)) (.fork (inst t v) (inst t w)) at h
      cases h with
      | fork el er =>
        exact .fork (universal out ml nv el u) (universal out mr nw er u)
termination_by structural p

/-- State invariance for one goal, including assignments that fall
    outside every tabulated class. -/
theorem equation_iff {u : Data C} (eq : eval H E t = eval H E u) {p q : Term C Unit}
    (m : inst b p ∈ support H E) (n : inst b q ∈ support H E) :
    Equates H (inst t p) (inst t q) ↔ Equates H (inst u p) (inst u q) := by
  cases h : eval H E t with
  | some k => exact replace_equation H (inside H E h (eq.symm.trans h)) p q
  | none =>
    exact ⟨fun e => universal H E h m n e u,
      fun e => universal H E (eq.symm.trans h) m n e t⟩

/-- Each non-universal goal selects a finite union of classes from
    its own presentation, independently of any other goals. -/
theorem finite_union {p q : Term C Unit}
    (m : inst b p ∈ support H E) (n : inst b q ∈ support H E)
    {w : Data C} (reject : ¬Equates H (inst w p) (inst w q)) (x : Data C) :
    Equates H (inst x p) (inst x q) ↔
      ∃ z ∈ support H E, Equates H (inst z p) (inst z q) ∧ Equates H x z := by
  constructor
  · intro e
    cases h : eval H E x with
    | none => exact (reject (universal H E h m n e w)).elim
    | some k =>
      obtain ⟨z,hz,rfl⟩ := origin H E h
      have eq := realized H E hz h
      exact ⟨z,hz,(replace_equation H eq p q).mp e,eq⟩
  · rintro ⟨z,_,hz,eq⟩
    exact (replace_equation H eq p q).mpr hz

end JCA.OneRigidVar
