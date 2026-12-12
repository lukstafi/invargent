import InvarGenT.Indexed.Arithmetic
import InvarGenT.Generation

namespace InvarGenT.Indexed
open Symbolic SortModel

def impossible : F := .atom (Test.eq (M := integers) (.lit (0 : Int)) (.lit (1 : Int)))
theorem absurdity (ρ : Val) : ¬valid ρ impossible := by exact Int.zero_ne_one

def eqn (m n : Num) : F := .atom (Test.eq m n)
def le (m n : Num) : F := .atom (Test.le m n)

def tests (ps : List Atom) : F := Form.conj (ps.map Form.atom)

theorem tests_iff (ps : List Atom) (ρ : Val) : valid ρ (tests ps) ↔ allHold ρ ps := by
  simp only [valid,tests,Form.holds_conj,List.forall_mem_map]
  rfl

def require (ps : List Atom) (q : F) : F :=
  if ps.isEmpty then q else .imp ps q

theorem require_iff (ps : List Atom) (q : F) (ρ : Val) :
    valid ρ (require ps q) ↔ (allHold ρ ps → valid ρ q) := by
  cases ps with
  | nil => simp [require,allHold]
  | cons => rfl

inductive TypeExpr where
  | int (n : Num)
  | bool
  | data (tag : Nat) (n : Num)
  | arr (s t : TypeExpr)
deriving DecidableEq

namespace TypeExpr

def eval (ρ : Val) : TypeExpr → Ty
  | .int n => .int (val ρ n)
  | .bool => .bool
  | .data k n => .data k [] [val ρ n]
  | .arr s t => .arr (s.eval ρ) (t.eval ρ)

def reads : TypeExpr → List Name
  | .int n | .data _ n => n.reads
  | .bool => []
  | .arr s t => s.reads ++ t.reads

def equal : TypeExpr → TypeExpr → F
  | .int m, .int n => eqn m n
  | .bool, .bool => .top
  | .data k m, .data j n => if k = j then eqn m n else impossible
  | .arr s t, .arr a b => .and (equal s a) (equal t b)
  | _, _ => impossible

theorem equal_iff (s t : TypeExpr) (ρ : Val) :
    valid ρ (s.equal t) ↔ s.eval ρ = t.eval ρ := by
  have no := absurdity ρ
  unfold valid at no ⊢
  induction s generalizing t with
  | data k m =>
    cases t with
    | data j n =>
      by_cases h : k = j
      · simp [equal,eval,h]; rfl
      · simp [equal,eval,h,no]
    | _ => simp [equal,eval,no]
  | arr s u ih jh => cases t <;> simp [equal,eval,no,ih,jh]
  | int => cases t <;> simp [equal,eval,no]; rfl
  | bool => cases t <;> simp [equal,eval,no]

theorem agree {ρ τ : Val} (s : TypeExpr) (h : ∀ x ∈ s.reads, ρ x = τ x) :
    s.eval ρ = s.eval τ := by
  induction s with
  | int n | data _ n => simp only [eval,val,Term.local_eval (M := integers) () ρ τ n h]
  | bool => rfl
  | arr s t ih jh =>
    simp only [reads,List.forall_mem_append] at h
    rw [eval,eval,ih h.1,jh h.2]

end TypeExpr

/-- Omitted indices map to themselves. -/
abbrev Instance := List (Name × Num)

def atName (σ : Instance) (x : Name) : Num := (σ.lookup x).getD (.var x)

def rename (σ : Instance) : Num → Num
  | .var x => atName σ x
  | .app f l r => .app f (rename σ l) (rename σ r)
  | t => t

def point (ρ : Val) (σ : Instance) : Val := fun x => val ρ (atName σ x)

theorem rename_val (ρ : Val) (σ : Instance) (t : Num) :
    val ρ (rename σ t) = val (point ρ σ) t := by
  unfold val
  induction t with
  | app _ _ _ ih jh => rw [rename,Term.eval,Term.eval,ih,jh]
  | _ => rfl

def changeTest (σ : Instance) : Atom → Atom
  | .eq l r => .eq (rename σ l) (rename σ r)
  | .le l r => .le (rename σ l) (rename σ r)

theorem change_all (ρ : Val) (σ : Instance) (ps : List Atom) :
    allHold ρ (ps.map (changeTest σ)) ↔ allHold (point ρ σ) ps := by
  rw [allHold,List.forall_mem_map]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  cases a with
  | eq l r =>
    change val ρ (rename σ l) = val ρ (rename σ r) ↔ _
    rw [rename_val,rename_val]; rfl
  | le l r =>
    change val ρ (rename σ l) ≤ val ρ (rename σ r) ↔ _
    rw [rename_val,rename_val]; rfl

def TypeExpr.apply (σ : Instance) : TypeExpr → TypeExpr
  | .int n => .int (rename σ n)
  | .bool => .bool
  | .data k n => .data k (rename σ n)
  | .arr s t => .arr (s.apply σ) (t.apply σ)

theorem TypeExpr.apply_eval (ρ : Val) (σ : Instance) (t : TypeExpr) :
    (t.apply σ).eval ρ = t.eval (point ρ σ) := by
  induction t <;> simp_all [apply,eval,rename_val]

end InvarGenT.Indexed
