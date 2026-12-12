import InvarGenT.Progress.Heap

namespace InvarGenT.Progress.Table
open Runtime Address

/-- A cursor either points into the allocation syntax, or follows
    an existing heap value. -/
inductive Cursor where
  | here (e : Expr)
  | stored (v : Address)

variable (d : Table) (ρ : Store Address) (x : Name) (root : Expr)

def edge : Expr → Cursor
  | .var y => if y = x then .here root else .stored (ρ y)
  | e => .here e

/-- Each edge consumes one component of the observation path.
    Returning to the root therefore needs no recursive value equation
    in the metalanguage. -/
def walk (c : Cursor) (path : List Nat) : Mark :=
  match c with
  | .stored v => v path
  | .here (.var y) => ρ y path
  | .here (.lit m) => .integer m
  | .here (.ctor k fields) =>
    match path with
    | [] => .block (d.tag k)
    | i::rest =>
      if h : i < k.arity then walk (edge ρ x root (fields ⟨i,h⟩)) rest
      else .integer 0
  | .here (.abs p m l r e) =>
    match path with
    | [] => .closure (d.code (.abs p m l r e))
    | i::rest => walk (edge ρ x root (.var i)) rest
  | .here _ => .integer 0

def recursive : Address := d.walk ρ x root (.here root)

def locate (e : Expr) : Address := d.walk ρ x root (edge ρ x root e)

theorem locate_var (y : Name) :
    d.locate ρ x root (.var y) = ρ.push x (d.recursive ρ x root) y := by
  simp only [locate,edge,Store.push]
  by_cases eq : y = x
  · rw [if_pos eq,if_pos eq]
    rfl
  · rw [if_neg eq,if_neg eq]
    funext path
    rw [walk]

theorem locate_field (k : Ctor) (fields : Fin k.arity → Expr) (i : Fin k.arity) :
    child (d.locate ρ x root (.ctor k fields)) i.val = d.locate ρ x root (fields i) := by
  funext path
  simp only [locate,child,edge,walk,dif_pos i.isLt]

theorem locate_store {n : Nat} (p : Fin n → Pat) (m : Fin n → Nat)
    (l r : (i : Fin n) → Fin (m i) → Expr) (e : Fin n → Expr) :
    child (d.locate ρ x root (.abs p m l r e)) = ρ.push x (d.recursive ρ x root) := by
  funext i
  rw [← locate_var]
  funext path
  unfold child locate
  simp only [edge,walk]

/-- Only identities inspected during allocation matter here.
    The instructions inside a closure are checked separately. -/
def noted : Expr → Prop
  | .ctor k fields => d.scope.ctor k ∧ ∀ i, noted (fields i)
  | .abs p m l r e => d.scope.fn (.abs p m l r e)
  | _ => True

theorem note {e} (h : d.scope.admits e) : d.noted e := by
  induction e with
  | abs => exact h.1
  | ctor _ _ ih => exact ⟨h.1,fun i => ih i (h.2 i)⟩
  | _ => trivial

theorem builds {e} (known : d.noted e) (shape : Structural e) :
    Build d.heap (ρ.push x (d.recursive ρ x root)) e (d.locate ρ x root e) := by
  induction e with
  | var y => rw [locate_var]; exact .var y
  | lit n => exact .lit (by simp [heap,locate,edge,walk])
  | abs p m l r e =>
    apply Build.closure
    rw [observe_closure known (by simp [locate,edge,walk]),locate_store]
  | ctor k fields ih =>
    apply Build.block (ws := fun i => d.locate ρ x root (fields i))
    · rw [observe_block known.1 (by simp [locate,edge,walk])]
      exact congrArg (Node.block k) (funext (d.locate_field ρ x root k fields))
    · exact fun i => ih i (known.2 i) (shape i)
  | _ => exact False.elim shape

theorem allocated (known : d.noted root) (shape : Structural root)
    (safe : root.RecValue (some x)) :
    Build d.heap (ρ.push x (d.recursive ρ x root)) root (d.recursive ρ x root) := by
  have h := d.builds ρ x root known shape
  have eq : d.locate ρ x root root = d.recursive ρ x root := by
    cases root with
    | var y =>
      have ne : y ≠ x := fun same => safe (congrArg some same.symm)
      unfold locate recursive
      rw [edge,if_neg ne]
      funext path
      rw [walk,walk]
    | _ => rfl
  rwa [eq] at h

end InvarGenT.Progress.Table

namespace InvarGenT.Progress.Table
open Runtime
variable (d : Table)

/-- A read-only model of allocation, including recursion. Physical
    sharing and address equality are unobservable in this core. -/
def machine (call : Name → Address → Option Address) : Machine Address where
  heap := d.heap
  tag := d.tag
  integer := Address.integer
  block := d.block
  closure := d.closure
  recursive := d.recursive
  call := call

theorem storage (ok : d.Closed) (call : Name → Address → Option Address) :
    (d.machine call).Storage d.scope where
  known := ok.covered
  distinct := by
    intro k j hk hj eq
    change d.tag k = d.tag j at eq
    change d.blockAt (d.tag k) = some k at hk
    rw [eq] at hk
    exact Option.some.inj (hk.symm.trans hj)
  closed := ok.supports
  integer := fun _ => rfl
  block := fun _ fields known => block_eq fields known
  closure := fun ρ _ known => closure_eq ρ known
  recursive := fun ρ x root known => d.allocated ρ x root (d.note known)

end InvarGenT.Progress.Table
