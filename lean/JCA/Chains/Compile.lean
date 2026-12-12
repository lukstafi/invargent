import JCA.Chains.Source

namespace JCA.Chains
open Binary (Cover Problem)

variable {I C X : Type}

inductive Goal where
  | test
  | colour
  | synchronize
  deriving DecidableEq

def allGoals : Cover Goal :=
  ⟨[.test,.colour,.synchronize],by intro i; cases i <;> simp⟩

def Goal.group : Goal → Bool
  | .test | .colour => false
  | .synchronize => true

def Goal.stage : Goal → Nat
  | .test | .synchronize => 0
  | .colour => 1

/-- Each union rule knows its colour and its origin. The middle two
    constructors implement D, the last constructor implements S. -/
inductive Rule (I C : Type) where
  | use (i : I) (e : Hyp C)
  | drop (i : I) (c : C)
  | squash (i : I)
  | forget (i : I) (c : C)

namespace Rule

def left (a : C) : Rule I C → Closed I C
  | .use i e => copy i e.1
  | .drop i c | .forget i c => atom i c
  | .squash i => fork (atom i a) (atom i a)

def right (a : C) (first : I) : Rule I C → Closed I C
  | .use i e => copy i e.2
  | .drop i _ | .squash i => atom i a
  | .forget _ c => atom first c

def enabled : Rule I C → Goal → Bool
  | .use _ _, .test | .use _ _, .colour => true
  | .drop _ _, .colour | .squash _, .colour => true
  | .forget _ _, .synchronize => true
  | _, _ => false

theorem monotone (r : Rule I C) (j i : Goal) (eq : j.group = i.group)
    (le : j.stage ≤ i.stage) (mem : r.enabled j = true) :
    r.enabled i = true := by
  cases j <;> cases i <;> cases r <;> simp_all [Goal.group, Goal.stage, enabled]

end Rule

namespace System

variable (R : System I C X) (first : I)

def pairs {A B : Type} (xs : Cover A) (ys : Cover B) : Cover (A × B) where
  items := xs.items.flatMap fun x => ys.items.map (fun y => (x,y))
  complete := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨x,xs.complete _,List.mem_map.mpr ⟨y,ys.complete _,rfl⟩⟩

def letters : Cover (Letter I C) where
  items := .nil :: .cell :: .fork :: (pairs R.goals R.constants).items.map
    (fun p => .atom p.1 p.2)
  complete := by
    intro g
    cases g with
    | nil | fork | cell => simp
    | atom i c =>
      exact .tail _ (.tail _ (.tail _ (List.mem_map.mpr
        ⟨(i,c),(pairs R.goals R.constants).complete _,rfl⟩)))

def tags (i : I) : List (Rule I C) :=
  .squash i :: (R.rules i).map (.use i) ++
    R.constants.items.map (.drop i) ++ R.constants.items.map (.forget i)

def table : List (Rule I C) := R.goals.items.flatMap R.tags

/-- Only copied rules need a membership test. Every declared constant
    is collapsed and identified with its reference copy. -/
def Admissible : Rule I C → Prop
  | .use i e => e ∈ R.rules i
  | _ => True

theorem table_exact (r : Rule I C) : r ∈ R.table ↔ R.Admissible r := by
  cases r <;> simp [table, tags, Admissible, List.mem_flatMap, R.goals.complete,
    R.constants.complete]

/-- The parser reserves index zero. Actual rules start at one.
    The default outside the table is never enabled by member. -/
def lookup (k : Nat) := R.table[k-1]?.getD (.squash first)
def member (g : Goal) (k : Nat) :=
  0 < k ∧ k ≤ R.table.length ∧ (R.lookup first k).enabled g = true

theorem numbered {r : Rule I C} {g : Goal} (ok : R.Admissible r)
    (active : r.enabled g = true) : ∃ k, R.member first g k ∧ R.lookup first k = r := by
  obtain ⟨j,h⟩ := List.mem_iff_getElem?.mp ((R.table_exact r).mpr ok)
  have eq : R.lookup first (j+1) = r := by simp [lookup,h]
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨j+1,⟨Nat.zero_lt_succ _,lt,by rw [eq]; exact active⟩,eq⟩

theorem lookup_ok {g : Goal} {k : Nat} (h : R.member first g k) :
    R.Admissible (R.lookup first k) := by
  obtain ⟨pos,le,_⟩ := h
  rw [← table_exact, lookup, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.getElem_mem _

def data : Cover (I × X) := pairs R.goals R.variables

/-- Keeping the trivial x₁ = x₁ coordinate lets both tuples use the
    same enumeration of variable copies. -/
def leftGoal : Goal → Open I C (I × X)
  | .test => pack (R.goals.items.map fun i => paint i (R.lhs i))
  | .colour | .synchronize => pack (R.data.items.map Pattern.hole)

def rightGoal : Goal → Open I C (I × X)
  | .test => pack (R.goals.items.map fun i => paint i (R.rhs i))
  | .colour => pack (R.data.items.map fun p => atom p.1 R.base)
  | .synchronize => pack (R.data.items.map fun p => .hole (first,p.2))

variable [DecidableEq I] [DecidableEq C]

def alphabet := Binary.layout R.letters allGoals arity R.table.length

def target : Problem R.alphabet (I × X) where
  left k := (R.lookup first k).left R.base
  right k := (R.lookup first k).right R.base first
  member := R.member first
  range _ _ h := ⟨h.1,Nat.lt_succ_of_le h.2.1⟩
  lhs := R.leftGoal
  rhs := R.rightGoal first
  group := Goal.group
  stage := Goal.stage
  chain j i eq le _ h := ⟨h.1,h.2.1,Rule.monotone _ j i eq le h.2.2⟩
  binary _ := rfl

def index : (R.target first).Index where
  goals := allGoals
  data := R.data
  checks g k := by change Decidable (R.member first g k); unfold member; infer_instance

/-- A convention for talking about conversion in a particular compiled
    goal while keeping the original system explicit. -/
abbrev Conv (g : Goal) (s t : Closed I C) := (R.target first).Converts g s t

theorem use_rule {r : Rule I C} {g : Goal} (ok : R.Admissible r)
    (active : r.enabled g = true) :
    R.Conv first g (r.left R.base) (r.right R.base first) := by
  obtain ⟨k,h,eq⟩ := R.numbered first ok active
  rw [← eq]
  exact .hyp k h

end System
end JCA.Chains
