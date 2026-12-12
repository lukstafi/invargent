import InvarGenT.Closure.Sound
import InvarGenT.Loading

namespace InvarGenT.Closure
open Runtime

/-- Indices here are positions in the numeric part of a type, after
    separating its type parameters. The absent position denotes zero. -/
abbrev Position := Option Nat

structure Bound where
  family : Nat
  lhs : Position
  rhs : Position
deriving DecidableEq, Repr

def index (args : List Int) : Position → Option Int
  | none => some 0
  | some i => args[i]?

def Bound.atom (b : Bound) : Ty → Option Prop
  | .data family _ args =>
    if family = b.family then do
      let l ← index args b.lhs
      let r ← index args b.rhs
      pure (l ≤ r)
    else none
  | _ => none

/-- An inapplicable fact is skipped when collecting field premises. -/
def Bound.holds (b : Bound) (t : Ty) : Prop :=
  ∀ p, b.atom t = some p → p

def positions (arity : Nat) : List Position := none :: (List.range arity).map some

def candidates (family arity : Nat) : List Bound :=
  (positions arity).flatMap fun l =>
    (positions arity).filterMap fun r => if l = r then none else some ⟨family,l,r⟩

theorem mem_candidates (family arity : Nat) (b : Bound) :
    b ∈ candidates family arity ↔ b.family = family ∧ b.lhs ∈ positions arity ∧
      b.rhs ∈ positions arity ∧ b.lhs ≠ b.rhs := by
  cases b with
  | mk f l r =>
    simp only [candidates,List.mem_flatMap,List.mem_filterMap]
    constructor
    · rintro ⟨x,mx,y,my,eq⟩
      split at eq
      · contradiction
      · cases eq; exact ⟨rfl,mx,my,by assumption⟩
    · rintro ⟨rfl,ml,mr,ne⟩
      exact ⟨_,ml,_,mr,if_neg ne⟩

/-- One constructor in the family table. The numeric guard sent to the
    solver may discard restrictions on the other sorts. -/
structure Entry where
  family : Nat
  ctor : Ctor
  result : ∀ a, ∃ ts ns, ctor.result a = Ty.data family ts ns
  numeric : ctor.Public → ctor.Hidden → Prop
  weaken : ∀ a b, ctor.guard a b → numeric a b

def Declared (es : List Entry) (k : Ctor) := ∃ e ∈ es, e.ctor = k

abbrev Solver := List Bound → Entry → Bound → Verdict

def Admissible (es : List Entry) (solve : Solver) :=
  ∀ old, ∀ e ∈ es, ∀ b, solve old e b = .proved →
    ∀ a h, e.numeric a h → (∀ i, Facts Bound.holds old (e.ctor.field a h i)) →
      Bound.holds b (e.ctor.result a)

def checkRules (solve : Solver) (old : List Bound) (b : Bound) : List Entry → Verdict
  | [] => .proved
  | e :: rest =>
    if e.family = b.family then
      match solve old e b with
      | .proved => checkRules solve old b rest
      | other => other
    else checkRules solve old b rest

theorem all_rules {solve : Solver} {old : List Bound} {b : Bound} {es : List Entry} :
    checkRules solve old b es = .proved ↔
      ∀ e ∈ es, e.family = b.family → solve old e b = .proved := by
  induction es with
  | nil => simp [checkRules]
  | cons e es ih =>
    rw [checkRules,List.forall_mem_cons,← ih]
    by_cases h : e.family = b.family
    · cases s : solve old e b <;> simp [s,h]
    · simp [h]

def search (es : List Entry) (pool : List Bound) (solve : Solver) : Search Bound where
  pool := pool
  ask old b := checkRules solve old b es

theorem reliable {solve : Solver} (es : List Entry) (trust : Admissible es solve)
    (pool : List Bound) :
    Search.Reliable (Rule (Declared es)) Bound.holds (search es pool solve) := by
  intro old b _ verdict t fields rule prev
  cases rule with
  | integer | boolean | arrow => intro p eq; cases eq
  | @block k a h decl guard =>
    obtain ⟨e,mem,rfl⟩ := decl
    by_cases same : e.family = b.family
    · apply trust old e mem b ((all_rules.mp verdict) _ mem same) a h (e.weaken _ _ guard)
      exact fun i => prev _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · obtain ⟨ts,ns,eq⟩ := e.result a
      rw [eq]
      simp [Bound.holds,Bound.atom,same]

def derived (es : List Entry) (pool : List Bound) (solve : Solver) : Invariant :=
  Facts Bound.holds (search es pool solve).solve.1

theorem accurate {V : Type} {heap : Heap V} {ext : External}
    {solve : Solver} {es : List Entry} (trust : Admissible es solve)
    (coverage : Covered heap (Declared es)) (pool : List Bound) :
    Accurate (derived es pool solve) ext heap :=
  (search es pool solve).holds _ _ (heap_unfolds coverage) (reliable es trust pool)

end InvarGenT.Closure

namespace InvarGenT.Closure
open Runtime Formula

/-- Quantify every instance of a constructor. At this interface a solver
    can use fewer premises, provided it validates the displayed query. -/
def obligation (old : List Bound) (e : Entry) (b : Bound) : Formula :=
  .all fun a => .all fun h =>
    .imp (e.numeric a h ∧ (∀ i, Facts Bound.holds old (e.ctor.field a h i)))
      (.atom (b.holds (e.ctor.result a)))

theorem admissible_of_queries {es : List Entry} {solve : Solver} {check : Prop → Formula → Prop}
    (trust : Reliable check)
    (proved : ∀ old, ∀ e ∈ es, ∀ b, solve old e b = .proved → Accepted check (obligation old e b)) :
    Admissible es solve := by
  intro old e mem b ok a h numeric fields
  have valid := accepted_holds trust (proved old e mem b ok)
  exact valid a h ⟨numeric,fields⟩

/-- ICFP safety with an actual finite candidate search. Sound positive
    solver answers suffice, including when other candidates time out. -/
theorem checked_with_search {V : Type} {heap : Heap V} {calls : Calls V} {ext : External}
    {foreign : Name → V} {solve : Solver} {es : List Entry} {pool : List Bound}
    {check : Prop → Formula → Prop} (trust : Reliable check)
    (proved : ∀ old, ∀ e ∈ es, ∀ b, solve old e b = .proved → Accepted check (obligation old e b))
    (coverage : Covered heap (Declared es))
    (prims : Contract (derived es pool solve) ext heap calls)
    {ρ program δ e η f Γ}
    (supplied : ∀ i ∈ program, Supplies (derived es pool solve) ext heap foreign i)
    (env : Models (Has (derived es pool solve) ext heap) ρ Γ)
    (ok : Checked check (derived es pool solve) Γ program)
    (focus : Focus heap calls foreign ρ program δ e)
    (path : Reaches heap calls δ e η f) :
    ¬ Failure ext (derived es pool solve) heap calls η f := by
  have ac := accurate (ext := ext) (admissible_of_queries trust proved) coverage pool
  have start := focus.ready ac prims supplied (checked_programs_are_typable trust ok) env
  exact safety ac prims start path

end InvarGenT.Closure
