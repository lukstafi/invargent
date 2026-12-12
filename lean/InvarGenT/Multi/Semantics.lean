import InvarGenT.Lattice.Least
import InvarGenT.Lattice.PairDecision

/- A list of simultaneous lattice witnesses. Each hidden name has a
   separate scope. Every witness is evaluated in the original environment,
   and no witness may refer to a hidden name. -/
namespace InvarGenT.Lattice.Multi

inductive Reading where
  | finiteJoins
  | pairs
deriving DecidableEq

variable {p : Order}

def Reading.accepts (r : Reading) (a : Model p) : Prop :=
  match r with
  | .finiteJoins => a.Negative
  | .pairs => a.Binary

def Reading.Live (r : Reading) (pre : List (Edge p)) :=
  ∃ a : Model p, r.accepts a ∧ ∃ ρ, Satisfies a ρ pre

/-- Once the premise is feasible, the two model classes give the same
    Boolean test. A Boolean row need not by itself be an admissible model. -/
theorem Reading.reduction {r : Reading} {pre : List (Edge p)}
    (live : r.Live pre) (e : Edge p) :
    (∀ a : Model p, r.accepts a → ∀ ρ, Satisfies a ρ pre → e.holds a ρ) ↔
      ∀ v : Point p, v.satisfies pre → e.holds v.atBit v.env := by
  cases r with
  | finiteJoins => exact prop_iff live e
  | pairs =>
    constructor
    · intro h v good
      obtain ⟨f,eq,b,ok⟩ := Pair.product (Pair.tests_of_sat live).1 good
      have row := (Point.edge f e).mp (h _ b _ ok) none
      rwa [eq] at row
    · intro h a _ ρ pre
      apply Classical.byContradiction
      intro no
      obtain ⟨v,ok,miss⟩ := a.distinguish ρ pre e no
      exact miss (h v ok)

/-- For terms a witness must work at every model, including infinite
    lattices. The premise is tested before the simultaneous replacement. -/
structure Task (p : Order) where
  pre : List (Edge p)
  goals : List (Edge p)
  hidden : List Name
  scope : Name → List Name

abbrev Terms (p : Order) := Name → Tree p

namespace Task
variable (D : Task p)

def available (x : Name) := (D.scope x).filter fun y => decide (y ∉ D.hidden)

def Scoped (t : Terms p) := ∀ x ∈ D.hidden, (t x).InScope (D.available x)

def assign (a : Model p) (ρ : Name → a.d.V) (t : Terms p) : Name → a.d.V :=
  fun x => if x ∈ D.hidden then (t x).eval a ρ else ρ x

def Works (r : Reading) (t : Terms p) :=
  ∀ a : Model p, r.accepts a → ∀ ρ, Satisfies a ρ D.pre →
    Satisfies a (D.assign a ρ t) D.goals

def Solution (r : Reading) (t : Terms p) := D.Scoped t ∧ D.Works r t

def Solvable (r : Reading) := ∃ t, D.Solution r t

def write (v : Point p) (f : Name → Bool) : Point p :=
  ⟨v.w, fun x => if x ∈ D.hidden then f x else v.env x⟩

def Local (t : Terms p) :=
  ∀ v : Point p, v.satisfies D.pre →
    (D.write v (fun x => v.val (t x))).satisfies D.goals

def subst (t : Terms p) : Tree p → Tree p
  | .name x => if x ∈ D.hidden then t x else .name x
  | .meet l r => .meet (subst t l) (subst t r)
  | .join l r => .join (subst t l) (subst t r)
  | u => u

theorem eval_subst (a : Model p) (ρ : Name → a.d.V) (t : Terms p) (s : Tree p) :
    (D.subst t s).eval a ρ = s.eval a (D.assign a ρ t) := by
  induction s with
  | name x => by_cases h : x ∈ D.hidden <;> simp [subst,Tree.eval,assign,h]
  | join | meet => simp_all [subst,Tree.eval]
  | _ => rfl

def instantiate (t : Terms p) (e : Edge p) : Edge p :=
  ⟨D.subst t e.left,D.subst t e.right⟩

theorem inst_iff (a : Model p) (ρ : Name → a.d.V) (t : Terms p) (e : Edge p) :
    (D.instantiate t e).holds a ρ ↔ e.holds a (D.assign a ρ t) := by
  simp [instantiate,Edge.holds,eval_subst]

theorem local_iff {r : Reading} (live : r.Live D.pre) (t : Terms p) :
    D.Local t ↔ D.Works r t := by
  constructor
  · intro good a model ρ pre e present
    apply (D.inst_iff ..).mp
    exact (Reading.reduction live _).mpr (fun v ok =>
      (D.inst_iff v.atBit v.env t e).mpr (good v ok e present)) a model ρ pre
  · intro good v ok e present
    apply (D.inst_iff v.atBit v.env t e).mp
    exact (Reading.reduction live _).mp (fun a model ρ pre =>
      (D.inst_iff ..).mpr (good a model ρ pre e present)) v ok

theorem vacuous {r : Reading} (no : ¬ r.Live D.pre) (t : Terms p) : D.Works r t :=
  fun a model ρ pre => (no ⟨a,model,ρ,pre⟩).elim

theorem default_scoped : D.Scoped (fun _ => .bot) := by
  intro x _
  simp [Tree.InScope,Tree.reads]

end Task
end InvarGenT.Lattice.Multi
