import InvarGenT.Recursion

/- Successful finite evaluations. A heap supplies addresses for all objects
   in a trace. Choosing a matching arm does not check whether an earlier
   arm also matches. Thus safety covers every possible successful choice. -/
namespace InvarGenT.Runtime

abbrev Calls (V : Type) := Name → V → V → Prop

variable {V : Type} {heap : Heap V} {mode : Mode} {inv : Invariant} {ext : External} {calls : Calls V}

def ContractAt (mode : Mode) (inv : Invariant) (ext : External) (heap : Heap V) (calls : Calls V) :=
  ∀ x u v a b, ext x a b → HasAt mode inv ext heap u a → calls x u v → HasAt mode inv ext heap v b

inductive Eval (heap : Heap V) (calls : Calls V) : Store V → Expr → V → Prop where
  | var {ρ} (x) : Eval heap calls ρ (.var x) (ρ x)
  | lit {ρ v n} : heap v = .integer n → Eval heap calls ρ (.lit n) v
  | add {ρ a b u v w m n} :
      Eval heap calls ρ a u → Eval heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → heap w = .integer (m+n) →
      Eval heap calls ρ (.add a b) w
  | scale {ρ a u v m k} :
      Eval heap calls ρ a u → heap u = .integer m → heap v = .integer (k*m) →
      Eval heap calls ρ (.scale k a) v
  | block {ρ v} {k : Ctor} {args : Fin k.arity → Expr} {ws : Fin k.arity → V} :
      (∀ i, Eval heap calls ρ (args i) (ws i)) → heap v = .block k ws →
      Eval heap calls ρ (.ctor k args) v
  | closure {ρ v n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} :
      heap v = .closure ρ (.abs p m l r e) → Eval heap calls ρ (.abs p m l r e) v
  | call {ρ f a fn arg x v} :
      Eval heap calls ρ f fn → Eval heap calls ρ a arg → heap fn = .primitive x →
      calls x arg v → Eval heap calls ρ (.app f a) v
  | apply {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr}
      (i : Fin n) {vs v} {u w : Fin (m i) → V} {s t : Fin (m i) → Int} :
      Eval heap calls ρ f fn → Eval heap calls ρ a arg →
      heap fn = .closure saved (.abs p m l r e) → Matches heap (p i) arg vs →
      (∀ j, Eval heap calls (saved.extend vs) (l i j) (u j)) →
      (∀ j, Eval heap calls (saved.extend vs) (r i j) (w j)) →
      (∀ j, heap (u j) = .integer (s j) ∧ heap (w j) = .integer (t j) ∧ s j ≤ t j) →
      Eval heap calls (saved.extend vs) (e i) v → Eval heap calls ρ (.app f a) v
  | assertLe {ρ a b e u v w m n} :
      Eval heap calls ρ a u → Eval heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → m ≤ n →
      Eval heap calls ρ e w → Eval heap calls ρ (.assertLe a b e) w
  | assertEq {ρ a b e u v w} :
      Eval heap calls ρ a u → Eval heap calls ρ b v →
      Eval heap calls ρ e w → Eval heap calls ρ (.assertEq a b e) w
  | letIn {ρ p a e u vs v} :
      Eval heap calls ρ a u → Matches heap p u vs →
      Eval heap calls (ρ.extend vs) e v → Eval heap calls ρ (.letIn p a e) v
  | letRec {ρ x σ rhs e u v} :
      Build heap (ρ.push x u) rhs u → Eval heap calls (ρ.push x u) e v →
      Eval heap calls ρ (.letRec x σ rhs e) v

theorem HasAt.read {u m n} (good : HasAt mode inv ext heap u (.int m))
    (eq : heap u = .integer n) : n = m := Node.integer.inj (eq.symm.trans good.integer)

theorem HasAt.primitive {v x s t} (good : HasAt mode inv ext heap v (.arr s t))
    (eq : heap v = .primitive x) : ext x s t := by
  have frame := good.observe
  rw [eq] at frame
  cases frame with
  | primitive h => exact h

theorem HasAt.enter {fn arg s t saved n} {p : Fin n → Pat} {m : Fin n → Nat}
    {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} {i : Fin n} {vs}
    (func : HasAt mode inv ext heap fn (.arr s t)) (value : HasAt mode inv ext heap arg s)
    (accurate : AccurateAt mode inv ext heap) (eq : heap fn = .closure saved (.abs p m l r e))
    (matched : Matches heap (p i) arg vs) :
    ∃ c Γ, Models (HasAt mode inv ext heap) (saved.extend vs) Γ ∧
      GuardChecks inv mode c Γ (l i) (r i) (e i) t := by
  have frame := func.observe
  rw [eq] at frame
  cases frame with
  | closure env typed =>
    cases typed with
    | abs arms =>
      obtain ⟨_, ok, body⟩ := Clause.enter (arms i) accurate matched value
      exact ⟨_, _, ok.models env, body⟩

theorem Matches.opening {ρ Γ c p e s t arg vs}
    (matched : Matches heap p arg vs) (value : HasAt mode inv ext heap arg s)
    (accurate : AccurateAt mode inv ext heap) (env : Models (HasAt mode inv ext heap) ρ Γ)
    (arm : Branch inv mode false c Γ p Fin.elim0 Fin.elim0 e s t) :
    ∃ Θ, Models (HasAt mode inv ext heap) (ρ.extend vs) Θ ∧ Judgment inv mode c Θ e t := by
  obtain ⟨_, aligned, guarded⟩ := Clause.enter arm accurate matched value
  cases guarded with
  | guards _ _ _ _ h => exact ⟨_, aligned.models env, h (fun i => Fin.elim0 i)⟩

theorem Eval.preserves (accurate : AccurateAt mode inv ext heap) (prims : ContractAt mode inv ext heap calls)
    {ρ e v c Γ t} (run : Eval heap calls ρ e v)
    (env : Models (HasAt mode inv ext heap) ρ Γ) (typed : Judgment inv mode c Γ e t) :
    HasAt mode inv ext heap v t := by
  induction run generalizing Γ c t with
  | var x => cases typed with
    | var h => exact env x t h
  | lit eq => cases typed; apply HasAt.close; rw [eq]; exact .integer _
  | add _ _ left right eq il ir =>
    cases typed with
    | add hl hr =>
      rw [(il env hl).read left, (ir env hr).read right] at eq
      apply HasAt.close; rw [eq]; exact .integer _
  | scale _ left eq il =>
    cases typed with
    | scale _ hl =>
      rw [(il env hl).read left] at eq
      apply HasAt.close; rw [eq]; exact .integer _
  | block _ eq ih =>
    cases typed with
    | ctor a b guard fields =>
      apply HasAt.close; rw [eq]
      exact .block a b guard fun i => ih i env (fields i)
  | closure eq =>
    cases typed with
    | abs arms =>
      apply HasAt.close; rw [eq]
      exact .closure env (.abs arms)
  | call _ _ eq step fi ai =>
    cases typed with
    | app hf ha => exact prims _ _ _ _ _ ((fi env hf).primitive eq) (ai env ha) step
  | apply i _ _ eq matched _ _ guards _ fi ai il ir body =>
    cases typed with
    | app hf ha =>
      obtain ⟨_, _, inner, guarded⟩ := (fi env hf).enter (ai env ha) accurate eq matched
      cases guarded with
      | guards a b left right go =>
        apply body inner (go ?_)
        intro j
        obtain ⟨el, er, le⟩ := guards j
        rw [(il j inner (left j)).read el, (ir j inner (right j)).read er] at le
        exact le
  | assertLe _ _ _ _ _ _ _ _ body =>
    cases typed with
    | assertLe _ _ _ he => exact body env he
  | assertEq _ _ _ _ _ body =>
    cases typed with
    | assertEq _ _ he => exact body env he
  | letIn _ matched _ ir ie =>
    cases typed with
    | letIn hr arm =>
      obtain ⟨_, inner, he⟩ := matched.opening (ir env hr) accurate env arm
      exact ie inner he
    | shared first types checks _ numeric go =>
      obtain ⟨Δ,common,aligned⟩ :=
        matched.common first (fun i => ir env (checks i)) numeric
      exact ie (aligned.models env) (go Δ common)
  | letRec built _ ih =>
    cases typed with
    | letRec safe defn _ he =>
      exact ih (env.push (recursive_allocation env safe built defn)) he

abbrev Contract {V : Type} := ContractAt (V := V) .single

end InvarGenT.Runtime
