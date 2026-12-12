import InvarGenT.Invariants.Arrows
import InvarGenT.Safety

namespace InvarGenT.Invariants
open Formula

/-- A block handles the recursive declarations on a continuation spine.
    Its leaves cannot bypass the scope check with a pre-elaborated let rec. -/
def Leaf : Expr → Prop
  | .var _ | .lit _ | .reject => True
  | .add a b | .app a b | .letIn _ a b => Leaf a ∧ Leaf b
  | .scale _ e => Leaf e
  | .ctor _ args => ∀ i, Leaf (args i)
  | .abs _ _ l r e => ∀ i, (∀ j, Leaf (l i j) ∧ Leaf (r i j)) ∧ Leaf (e i)
  | .assertLe a b e | .assertEq a b e => Leaf a ∧ Leaf b ∧ Leaf e
  | .letRec .. => False

/-- An expected type is fixed before any local declaration. In particular
    the names a declaration introduces cannot change the final target. -/
inductive Expected where
  | ordinary (t : Ty)
  | written (ρ : Val) (a : Annotation)

namespace Expected

def type : Expected → Ty
  | .ordinary t => t
  | .written ρ a => a.eval ρ

def chain : Expected → Bool
  | .ordinary _ => false
  | .written .. => true

def goal (inv : Invariant) (Γ : Env) (e : Expr) : Expected → Formula
  | .ordinary t => gen inv false Γ e t
  | .written ρ a => onArrows inv ρ Γ e a

theorem typed {inv : Invariant} {Γ : Env} {e : Expr} {out : Expected}
    (ok : (out.goal inv Γ e).Holds) : Typed inv out.chain Γ e out.type := by
  cases out with
  | ordinary => exact (gen_iff ..).mp ok
  | written => exact onArrows_typed ok

end Expected

inductive Block where
  | finish (e : Expr)
  | bind (x : Name) (s : Spec) (rhs : Expr) (rest : Block)

abbrev Gate := Scope → Spec → Bool

namespace Block

/-- The same fresh witnesses must work for the entire scheme, its
    inhabitation check and the continuation. The generalized parameters
    are local to the check of the definition. -/
def goal (gate : Gate) (inv : Invariant) (C : Scope) (ρ : Val)
    (Γ : Env) (out : Expected) : Block → Formula
  | .finish e => .both (.atom (Leaf e)) (out.goal inv Γ e)
  | .bind x s rhs rest =>
    .both (.atom (Leaf rhs ∧ rhs.RecValue (some x)))
      (.ex fun w : Val =>
        let σ := C.bind s ρ w
        let ctx := Γ.push x (s.instances σ)
        .both (.all fun u : Val =>
          let ν := C.enter s ρ w u
          .imp (s.admits ν) (checkDef inv (gate C s) ν ctx rhs s.type))
          (.both (.ex fun u : Val => .atom (s.admits (C.enter s ρ w u)))
            (goal gate inv (C.resume s) σ ctx out rest)))

/-- The core expression keeps the local schemes selected by the witnesses.
    Generalized parameters remain abstract in these schemes. -/
def realize (C : Scope) (ρ : Val) (choices : Nat → Val) : Block → Expr
  | .finish e => e
  | .bind x s rhs rest =>
    let σ := C.bind s ρ (choices 0)
    .letRec x (s.instances σ) rhs (realize (C.resume s) σ (fun n => choices (n+1)) rest)

variable {gate : Gate} {inv : Invariant} {C : Scope} {ρ : Val}
  {Γ : Env} {out : Expected} {b : Block}

theorem holds_bind {x : Name} {s : Spec} {rhs : Expr} {rest : Block} :
    (goal gate inv C ρ Γ out (.bind x s rhs rest)).Holds ↔
      (Leaf rhs ∧ rhs.RecValue (some x)) ∧
      ∃ w : Val, (∀ u, s.admits (C.enter s ρ w u) →
         (checkDef inv (gate C s) (C.enter s ρ w u)
           (Γ.push x (s.instances (C.bind s ρ w))) rhs s.type).Holds) ∧
        (∃ u, s.admits (C.enter s ρ w u)) ∧
        (goal gate inv (C.resume s) (C.bind s ρ w)
          (Γ.push x (s.instances (C.bind s ρ w))) out rest).Holds := by
  rw [goal]
  simp only [Holds]

theorem sound (ok : (goal gate inv C ρ Γ out b).Holds) :
    ∃ choices, Typed inv out.chain Γ (b.realize C ρ choices) out.type := by
  induction b generalizing C ρ Γ with
  | finish e =>
    rw [goal, Holds] at ok
    exact ⟨fun _ => ρ, Expected.typed ok.2⟩
  | bind x s rhs rest ih =>
    obtain ⟨⟨_,value⟩,w,check,⟨u,live⟩,cont⟩ := holds_bind.mp ok
    obtain ⟨ws,typed⟩ := ih cont
    let choices : Nat → Val := fun n => match n with | 0 => w | k+1 => ws k
    refine ⟨choices, ?_⟩
    rw [realize]
    refine .letRec value ?_ ⟨_, u, live, rfl⟩ typed
    rintro _ ⟨j,admitted,rfl⟩
    exact checkDef_typed (check j admitted)

theorem checked {solver : Prop → Formula → Prop} (reliable : Reliable solver)
    (ok : Accepted solver (goal gate inv C ρ Γ out b)) :
    ∃ choices, Typed inv out.chain Γ (b.realize C ρ choices) out.type :=
  sound (accepted_holds reliable ok)

open Runtime

/-- The runtime ignores schemes. Two realizations can differ in every
    local scheme but share the executable code and the same heap. -/
inductive Replay : Expr → Expr → Prop where
  | same (e : Expr) : Replay e e
  | bind {x : Name} {s t : Scheme} {rhs e f : Expr} :
      Replay e f → Replay (.letRec x s rhs e) (.letRec x t rhs f)

theorem compatible (b : Block) (C : Scope) (ρ τ : Val) (ws zs : Nat → Val) :
    Replay (b.realize C ρ ws) (b.realize C τ zs) := by
  induction b generalizing C ρ τ ws zs with
  | finish e => exact .same e
  | bind _ _ _ _ ih => exact .bind (ih ..)

variable {V : Type} {heap : Heap V} {calls : Calls V} {store δ : Store V}
    {e f next : Expr}

theorem Replay.step (rel : Replay e f) (go : Visit heap calls store e δ next) :
    ∃ g, Visit heap calls store f δ g ∧ Replay next g := by
  cases rel with
  | same => exact ⟨_,go,.same _⟩
  | bind rest =>
    cases go with
    | direct d => cases d
    | recBody built => exact ⟨_, .recBody built, rest⟩

theorem Replay.path (rel : Replay e f) (go : Reaches heap calls store e δ next) :
    ∃ g, Reaches heap calls store f δ g ∧ Replay next g := by
  induction go with
  | here => exact ⟨_,.here,rel⟩
  | next _ step ih =>
    obtain ⟨_,prefixPath,sim⟩ := ih
    obtain ⟨_,edge,residual⟩ := sim.step step
    exact ⟨_, .next prefixPath edge, residual⟩

theorem Replay.failure {ext : External} (rel : Replay e f)
    (bad : Failure ext inv heap calls δ e) : Failure ext inv heap calls δ f := by
  cases rel with
  | same => exact bad
  | bind => cases bad

/-- Safety belongs to the typing rule for actual values. It does not
    depend on how conservative the syntactic permission test is. -/
theorem safe {V : Type} {heap : Heap V} {ext : External} {calls : Calls V}
    {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat} {store : Store V}
    {solver : Prop → Formula → Prop} (reliable : Reliable solver)
    (coverage : Covered heap declared) (rounds : Rounds (Rule declared) facts)
    (prims : Contract (facts r) ext heap calls)
    (env : Models (Has (facts r) ext heap) store Γ)
    (ok : Accepted solver (goal gate (facts r) C ρ Γ out b)) :
    ∀ choices δ e, Reaches heap calls store (b.realize C ρ choices) δ e →
      ¬ Failure ext (facts r) heap calls δ e := by
  obtain ⟨ws,typed⟩ := checked reliable ok
  intro zs δ e path failure
  obtain ⟨_,run,rel⟩ := (compatible b C ρ ρ zs ws).path path
  exact safety (accurate_round coverage rounds r) prims ⟨_,_,_,env,typed⟩ run
    (rel.failure failure)

end Block
end InvarGenT.Invariants
