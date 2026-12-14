import JCA.Designated.Leading

namespace JCA.Designated
open Pattern

abbrev Comparison (n : Nat) := Fin n → Fin n → Prop

variable {S X B : Type} {rank : S → Nat} {n : Nat}

/-- A strict block boundary means strictly to the left across at least
    one quantifier alternation. Same-kind adjacent moves share a block. -/
def Before (U : Mask n) (i j : Fin n) :=
  i < j ∧ ∃ k, i < k ∧ k ≤ j ∧ ¬ (U i ↔ U k)

/-- Arguments are the universal occurrence and its designated partner.
    The thesis uses the reflexive comparison. -/
def reflexive (U : Mask n) : Comparison n := fun u k => ¬ Before U k u

/-- Alternative comparison used by the strict-order reductions. -/
def strict (U : Mask n) : Comparison n := fun u k => Before U k u

theorem refl (U : Mask n) (i) : reflexive U i i := fun h => (Nat.lt_irrefl i.val h.1)

theorem not_strict_refl (U : Mask n) (i) : ¬ strict U i i := fun h => Nat.lt_irrefl i.val h.1

def finiteExists (f : Fin n → Prop) [DecidablePred f] : Decidable (∃ i, f i) :=
  decidable_of_iff ((Certificate.names n).any (fun i => decide (f i)) = true)
    (by simp [List.any_eq_true,Certificate.mem_names])

attribute [local instance] finiteExists

instance decideBefore (U : Mask n) [DecidablePred U] (i j) : Decidable (Before U i j) := by
  unfold Before; infer_instance

instance decideReflexive (U : Mask n) [DecidablePred U] : DecidableRel (reflexive U) :=
  fun _ _ => by unfold reflexive; infer_instance

instance decideStrict (U : Mask n) [DecidablePred U] : DecidableRel (strict U) :=
  fun _ _ => by unfold strict; infer_instance

def head? (e : Eqn rank X) : Option X :=
  match e.lhs with
  | .hole x => some x
  | .node .. => none

/-- Oriented idempotent substitution syntax. Left sides are distinct
    names and none occurs on any right side. -/
def Solved (E : Constraint rank X) :=
  (E.map head?).Nodup ∧ ∀ e ∈ E, (head? e).isSome ∧
    ∀ x ∈ e.rhs.vars, some x ∉ E.map head?

def Uses (e : Eqn rank (Var n B)) (i : Fin n) :=
  Sum.inl i ∈ e.lhs.vars ∨ Sum.inl i ∈ e.rhs.vars

theorem uses_iff (e : Eqn rank (Var n B)) (i : Fin n) :
    Uses e i ↔ occurs (.inl i) e.lhs ∨ occurs (.inl i) e.rhs := by simp [Uses]

variable (U K : Mask n) (order : Comparison n)

def Scoped (e : Eqn rank (Var n B)) :=
  (∃ k, K k ∧ Uses e k) →
    ∀ u, U u → Uses e u → ∃ k, K k ∧ Uses e k ∧ order u k

/-- The exemption plays the original atom in isolation, with no
    designated substitution and with its private variables free. -/
def Weak (E : Matrix rank n B) :=
  ∀ e ∈ E, Scoped U K order e ∨ Valid U [e]

def Oriented (e : Eqn rank (Var n B)) :=
  ∀ k, K k → head? e = some (.inl k) → ∀ u, U u → Uses e u → order u k

def Strong (E : Matrix rank n B) :=
  Solved E ∧ ∀ e ∈ E, Oriented U K order e

inductive Rule where
  | weak
  | strong
  | both
  deriving DecidableEq, Repr

def Escape (mode : Rule) (E : Matrix rank n B) :=
  match mode with
  | .weak => Weak U K order E
  | .strong => Strong U K order E
  | .both => Weak U K order E ∧ Strong U K order E

theorem both_suffice (mode) {E : Matrix rank n B}
    (w : Weak U K order E) (s : Strong U K order E) : Escape U K order mode E := by
  cases mode with
  | weak => exact w
  | strong => exact s
  | both => exact ⟨w,s⟩

theorem weak_empty (E : Matrix rank n B) : Weak U (fun _ => False) order E :=
  fun _ _ => .inl (fun ⟨_,h,_⟩ => h.elim)

variable {I : Type} (T : Mask n) (mode : Rule)
    (D C : I → Constraint rank (Fin n))

def TailAnswer (E : Matrix rank n B) :=
  Escape U K order mode E ∧ Trailing U T E ∧ Answers D C (projects E)

def HasTail := ∃ (X : Type) (E : Matrix rank n X), TailAnswer U K order T mode D C E

variable [DecidablePred T]

def LeadAnswer (R : Read n B) (E : Matrix rank n B) :=
  Escape U K order mode E ∧ Leading U T R E ∧ Answers D C (projects E)

/-- The public policy and the permission to read each private input may
    be set independently. For synthesis the latter is uniform per
    witness, so it works for any choice of private alphabet. -/
def reads (publicRead : Comparison n) (privateRead : Mask n) : Read n B :=
  fun i => Sum.elim (publicRead i) (fun _ => privateRead i)

def HasLead (publicRead : Comparison n) (privateRead : Mask n) :=
  ∃ (X : Type) (E : Matrix rank n X),
    LeadAnswer U K order T mode D C (reads publicRead privateRead) E

end JCA.Designated
