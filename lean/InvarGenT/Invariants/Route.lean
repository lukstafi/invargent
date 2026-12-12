import InvarGenT.Invariants.Block
import InvarGenT.Invariants.GuardSplit

/- Track the quantifiers and scheme guards on the way to a local
   declaration. On a right-hand side we pass through a universal guard.
   In the continuation we pass only the fresh existential witnesses. -/
namespace InvarGenT.Invariants
open Runtime

inductive Route where
  | here
  | rhs (outer : Spec) (tail : Route)
  | cont (outer : Spec) (tail : Route)

namespace Route

def scope : Route → Scope → Scope
  | .here, C => C
  | .rhs s r, C => r.scope (C.inside s)
  | .cont s r, C => r.scope (C.resume s)

/-- Check each enclosing guard where it is bound. Later shadowing cannot
    erase a dependency seen on the way in. -/
def guards : Route → Scope → Bool
  | .here, _ => true
  | .rhs s r, C => C.separate s && r.guards (C.inside s)
  | .cont s r, C => r.guards (C.resume s)

def permit (r : Route) (C : Scope) (s : Spec) :=
  r.guards C && (r.scope C).filtered s

/-- Pass a flag for the enclosing guards to each declaration of the
    target block. The local environment still changes at each binding. -/
def protectedGate (r : Route) (C : Scope) : Gate :=
  fun D s => r.guards C && D.filtered s

/-- Some legal choices reach the target. -/
def Possible : Route → Scope → Val → (Val → Prop) → Prop
  | .here, _, ρ, P => P ρ
  | .rhs s r, C, ρ, P =>
    ∃ w u, s.admits (C.enter s ρ w u) ∧ r.Possible (C.inside s) (C.enter s ρ w u) P
  | .cont s r, C, ρ, P =>
    ∃ w, (∃ u, s.admits (C.enter s ρ w u)) ∧ r.Possible (C.resume s) (C.bind s ρ w) P

/-- The solver can meet the obligation. Its choice of w precedes the
    universal u. Choices in deeper scopes may depend on u. -/
def Required : Route → Scope → Val → (Val → Prop) → Prop
  | .here, _, ρ, Q => Q ρ
  | .rhs s r, C, ρ, Q =>
    ∃ w, (∃ u, s.admits (C.enter s ρ w u)) ∧
      ∀ u, s.admits (C.enter s ρ w u) → r.Required (C.inside s) (C.enter s ρ w u) Q
  | .cont s r, C, ρ, Q =>
    ∃ w, (∃ u, s.admits (C.enter s ρ w u)) ∧ r.Required (C.resume s) (C.bind s ρ w) Q

variable {r : Route} {C : Scope} {ρ τ : Val}

/-- No guard may discard every generalized instance. -/
theorem selected {Q : Val → Prop} (checked : r.Required C τ Q) : ∃ ν, Q ν := by
  induction r generalizing C τ with
  | here => exact ⟨τ,checked⟩
  | cont _ _ ih =>
    obtain ⟨_,_,next⟩ := checked
    exact ih next
  | rhs _ _ ih =>
    obtain ⟨_,⟨u,admitted⟩,go⟩ := checked
    exact ih (go u admitted)

/-- Replay the same generalized parameters throughout a nested obligation,
    even when a different strategy chooses every existential witness. -/
theorem transfer (ok : r.guards C = true) (vary : C.Varies ρ τ)
    {P Q : Val → Prop} (live : r.Possible C ρ P) (checked : r.Required C τ Q) :
    ∃ μ ν, (r.scope C).Varies μ ν ∧ P μ ∧ Q ν := by
  induction r generalizing C ρ τ with
  | here => exact ⟨ρ,τ,vary,live,checked⟩
  | cont s r ih =>
    obtain ⟨w,_,next⟩ := live
    obtain ⟨z,_,go⟩ := checked
    exact ih ok (vary.resume s w z) next go
  | rhs s r ih =>
    obtain ⟨w,u,admitted,next⟩ := live
    obtain ⟨z,⟨_,instanceOk⟩,go⟩ := checked
    obtain ⟨clean,rest⟩ := Bool.and_eq_true_iff.mp ok
    exact ih rest (vary.inside s w z u) next
      (go u (Scope.exchange clean vary admitted instanceOk))

/-- A live argument and a checked unguarded reject are incompatible under
    a protected sequence of scheme guards. Ordinary control-flow tests
    are outside this statement. -/
theorem no_hidden_arm {V : Type} {heap : Heap V} {ext : External}
    {declared : Ctor → Prop} {facts : Nat → Invariant} {round : Nat}
    {s : Spec} {n : Nat} {p : Fin n → Pat} {m : Fin n → Nat}
    {l q : (i : Fin n) → Fin (m i) → Expr} {body : Fin n → Expr}
    {a b : Annotation} {x : Name} {rest : Block} {gate : Gate}
    {env : Val → Env} {out : Val → Expected}
    (ty : s.type = .arr a b) (ok : r.permit C s = true)
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (i : Fin n) (unguarded : m i = 0) (negative : body i = .reject)
    (vary : C.Varies ρ τ)
    (live : r.Possible C ρ fun μ =>
      ∃ w u v vs, s.admits ((r.scope C).enter s μ w u) ∧
        Has (facts round) ext heap v (a.eval ((r.scope C).enter s μ w u)) ∧
        Matches heap (p i) v vs)
    (checked : r.Required C τ fun ν =>
      (Block.goal gate (facts round) (r.scope C) ν (env ν) (out ν)
        (.bind x s (.abs p m l q body) rest)).Holds) : False := by
  obtain ⟨clean,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,same,⟨w,u,_,_,admitted,value,matched⟩,obligation⟩ :=
    transfer clean vary live checked
  obtain ⟨_,z,check,⟨_,instanceOk⟩,_⟩ := Block.holds_bind.mp obligation
  have path : Domain s.type 0 a := ty.symm ▸ Domain.first a b
  have cleanType := Scope.filtered_allow last
  have cleanGuard := (Bool.and_eq_true_iff.mp last).2
  have typed := checkDef_typed (check u (Scope.exchange cleanGuard same admitted instanceOk))
  rw [ty, Annotation.eval, ← Scope.stable_domain cleanType path same w z u] at typed
  cases typed with
  | abs arms =>
    obtain ⟨_,_,arm⟩ := Clause.enter (arms i) (accurate_round coverage rounds round) matched value
    cases arm with
    | guards _ _ _ _ go =>
      have bad := go fun k => by have := k.isLt; omega
      rw [negative] at bad
      cases bad

/-- A total pattern (wildcard or binder) cannot hide a live reject with
    the protected gate. If any enclosing guard is suspect, we must
    instead check the body without argument facts at a scheme instance. -/
theorem no_vacuous_reject {V : Type} {heap : Heap V} {ext : External}
    {declared : Ctor → Prop} {facts : Nat → Invariant} {round : Nat}
    {s : Spec} {n : Nat} {p : Fin n → Pat} {m : Fin n → Nat}
    {l q : (i : Fin n) → Fin (m i) → Expr} {body : Fin n → Expr}
    {a b : Annotation} {x : Name} {rest : Block}
    {env : Val → Env} {out : Val → Expected}
    (ty : s.type = .arr a b)
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (i : Fin n) (total : ∀ t, ∃ Δ, (p i).Binds t Δ)
    (unguarded : m i = 0) (negative : body i = .reject)
    (vary : C.Varies ρ τ)
    (live : r.Possible C ρ fun μ =>
      ∃ w u v vs, s.admits ((r.scope C).enter s μ w u) ∧
        Has (facts round) ext heap v (a.eval ((r.scope C).enter s μ w u)) ∧
        Matches heap (p i) v vs)
    (checked : r.Required C τ fun ν =>
      (Block.goal (r.protectedGate C) (facts round) (r.scope C) ν (env ν) (out ν)
        (.bind x s (.abs p m l q body) rest)).Holds) : False := by
  cases ok : r.permit C s with
  | true => exact no_hidden_arm ty ok coverage rounds i unguarded negative vary live checked
  | false =>
    obtain ⟨_,obligation⟩ := selected checked
    obtain ⟨_,_,proof,⟨u,admitted⟩,_⟩ := Block.holds_bind.mp obligation
    have instanceOk := proof u admitted
    have disabled : r.protectedGate C (r.scope C) s = false := ok
    rw [disabled, checkDef, if_neg (by decide : ¬ false = true), ty, Annotation.eval,
      gen_iff] at instanceOk
    cases instanceOk with
    | abs arms =>
      cases arms i with
      | arm _ arm =>
        obtain ⟨Δ,binds⟩ := total _
        cases arm Δ binds (fun no => by contradiction) with
        | guards _ _ _ _ go =>
          have bad := go fun k => by have := k.isLt; omega
          rw [negative] at bad
          cases bad

end Route
end InvarGenT.Invariants
