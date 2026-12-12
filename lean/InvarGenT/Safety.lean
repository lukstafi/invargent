import InvarGenT.Evaluation

/- Evaluating only successful runs would omit the very assertions we
   want to exclude. A visit describes the next subexpression a run might
   start. Earlier arguments need not have succeeded when their results
   are irrelevant to the choice. This overapproximates evaluation order. -/
namespace InvarGenT.Runtime

variable {V : Type} {heap : Heap V} {mode : Mode} {inv : Invariant} {ext : External} {calls : Calls V}

inductive Direct : Expr → Expr → Prop where
  | addLeft {a b} : Direct (.add a b) a
  | addRight {a b} : Direct (.add a b) b
  | scale {k a} : Direct (.scale k a) a
  | field {k : Ctor} {es : Fin k.arity → Expr} (i) : Direct (.ctor k es) (es i)
  | fn {a b} : Direct (.app a b) a
  | arg {a b} : Direct (.app a b) b
  | leLeft {a b e} : Direct (.assertLe a b e) a
  | leRight {a b e} : Direct (.assertLe a b e) b
  | leBody {a b e} : Direct (.assertLe a b e) e
  | eqLeft {a b e} : Direct (.assertEq a b e) a
  | eqRight {a b e} : Direct (.assertEq a b e) b
  | eqBody {a b e} : Direct (.assertEq a b e) e
  | rhs {p a e} : Direct (.letIn p a e) a

theorem Direct.typed {e f c Γ t} (d : Direct e f) (h : Judgment inv mode c Γ e t) :
    ∃ u, Judgment inv mode false Γ f u := by
  cases d <;> cases h
  all_goals first | exact ⟨_, by assumption⟩ | exact ⟨_, (by apply_assumption <;> assumption)⟩

def Passed (heap : Heap V) (calls : Calls V) (ρ : Store V) (a b : Expr) :=
  ∃ u v m n, Eval heap calls ρ a u ∧ Eval heap calls ρ b v ∧
    heap u = .integer m ∧ heap v = .integer n ∧ m ≤ n

theorem comparison {ρ c d Γ a b m n u v i j}
    (accurate : AccurateAt mode inv ext heap) (prims : ContractAt mode inv ext heap calls)
    (env : Models (HasAt mode inv ext heap) ρ Γ)
    (left : Judgment inv mode c Γ a (.int m)) (right : Judgment inv mode d Γ b (.int n))
    (el : Eval heap calls ρ a u) (er : Eval heap calls ρ b v)
    (hl : heap u = .integer i) (hr : heap v = .integer j) :
    i ≤ j ↔ m ≤ n := by
  rw [(el.preserves accurate prims env left).read hl,
      (er.preserves accurate prims env right).read hr]

inductive Visit (heap : Heap V) (calls : Calls V) :
    Store V → Expr → Store V → Expr → Prop where
  | direct {ρ e f} : Direct e f → Visit heap calls ρ e ρ f
  | opening {ρ p rhs e v vs} :
      Eval heap calls ρ rhs v → Matches heap p v vs →
      Visit heap calls ρ (.letIn p rhs e) (ρ.extend vs) e
  | recBody {ρ x σ rhs e v} :
      Build heap (ρ.push x v) rhs v →
      Visit heap calls ρ (.letRec x σ rhs e) (ρ.push x v) e
  | arm {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr}
      (i : Fin n) {vs next} :
      Eval heap calls ρ f fn → Eval heap calls ρ a arg →
      heap fn = .closure saved (.abs p m l r e) → Matches heap (p i) arg vs →
      ((∃ j, next = l i j ∨ next = r i j) ∨
        (next = e i ∧ ∀ j, Passed heap calls (saved.extend vs) (l i j) (r i j))) →
      Visit heap calls ρ (.app f a) (saved.extend vs) next

def ReadyAt (mode : Mode) (inv : Invariant) (ext : External) (heap : Heap V) (ρ : Store V) (e : Expr) :=
  ∃ Γ c t, Models (HasAt mode inv ext heap) ρ Γ ∧ Judgment inv mode c Γ e t

theorem Visit.ready (accurate : AccurateAt mode inv ext heap) (prims : ContractAt mode inv ext heap calls)
    {ρ e δ f} (step : Visit heap calls ρ e δ f) (start : ReadyAt mode inv ext heap ρ e) :
    ReadyAt mode inv ext heap δ f := by
  obtain ⟨Γ, c, t, env, typed⟩ := start
  cases step with
  | direct d =>
    obtain ⟨_, h⟩ := d.typed typed
    exact ⟨_, _, _, env, h⟩
  | opening eval matched =>
    cases typed with
    | letIn h arm =>
      obtain ⟨_, inner, he⟩ := matched.opening (eval.preserves accurate prims env h) accurate env arm
      exact ⟨_, _, _, inner, he⟩
    | shared first types checks _ numeric go =>
      obtain ⟨Δ,common,aligned⟩ := matched.common first
        (fun i => eval.preserves accurate prims env (checks i)) numeric
      exact ⟨_,_,_,aligned.models env,go Δ common⟩
  | recBody built =>
    cases typed with
    | letRec safe defn _ he =>
      exact ⟨_, _, _, env.push (recursive_allocation env safe built defn), he⟩
  | arm i ef ea eq matched next =>
    cases typed with
    | app hf ha =>
      have func := ef.preserves accurate prims env hf
      obtain ⟨_, _, inner, guarded⟩ :=
        func.enter (ea.preserves accurate prims env ha) accurate eq matched
      cases guarded with
      | guards a b left right go =>
        rcases next with ⟨j, rfl | rfl⟩ | ⟨rfl, passed⟩
        · exact ⟨_, _, _, inner, left j⟩
        · exact ⟨_, _, _, inner, right j⟩
        · refine ⟨_, _, _, inner, go ?_⟩
          intro j
          obtain ⟨_, _, _, _, el, er, hl, hr, ok⟩ := passed j
          exact (comparison accurate prims inner (left j) (right j) el er hl hr).mp ok

/-- The final expression need not terminate or even take a single step. -/
inductive Reaches (heap : Heap V) (calls : Calls V) (ρ : Store V) (e : Expr) :
    Store V → Expr → Prop where
  | here : Reaches heap calls ρ e ρ e
  | next {δ f η g} : Reaches heap calls ρ e δ f → Visit heap calls δ f η g →
      Reaches heap calls ρ e η g

theorem Reaches.ready (accurate : AccurateAt mode inv ext heap) (prims : ContractAt mode inv ext heap calls)
    {ρ e δ f} (path : Reaches heap calls ρ e δ f) (start : ReadyAt mode inv ext heap ρ e) :
    ReadyAt mode inv ext heap δ f := by
  induction path with
  | here => exact start
  | next _ step ih => exact step.ready accurate prims ih

/-- Bad primitive arguments are detectable before a primitive returns.
    The last case therefore requires no call result. -/
inductive FailureAt (mode : Mode) (ext : External) (inv : Invariant) (heap : Heap V) (calls : Calls V) :
    Store V → Expr → Prop where
  | reject {ρ} : FailureAt mode ext inv heap calls ρ .reject
  | assertion {ρ a b e u v m n} :
      Eval heap calls ρ a u → Eval heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → ¬ m ≤ n →
      FailureAt mode ext inv heap calls ρ (.assertLe a b e)
  | primitive {ρ f a fn arg x} :
      Eval heap calls ρ f fn → Eval heap calls ρ a arg → heap fn = .primitive x →
      (¬ ∃ s t, ext x s t ∧ HasAt mode inv ext heap arg s) →
      FailureAt mode ext inv heap calls ρ (.app f a)

theorem safety (accurate : AccurateAt mode inv ext heap) (prims : ContractAt mode inv ext heap calls)
    {ρ e δ f} (start : ReadyAt mode inv ext heap ρ e) (path : Reaches heap calls ρ e δ f) :
    ¬ FailureAt mode ext inv heap calls δ f := by
  obtain ⟨_, _, _, env, typed⟩ := path.ready accurate prims start
  intro fail
  cases fail with
  | reject => cases typed
  | assertion el er hl hr bad =>
    cases typed with
    | assertLe left right le _ =>
      exact bad ((comparison accurate prims env left right el er hl hr).mpr le)
  | primitive ef ea eq bad =>
    cases typed with
    | app hf ha =>
      exact bad ⟨_, _, (ef.preserves accurate prims env hf).primitive eq,
        ea.preserves accurate prims env ha⟩

abbrev Ready {V : Type} := ReadyAt (V := V) .single
abbrev Failure {V : Type} := FailureAt (V := V) .single

end InvarGenT.Runtime
