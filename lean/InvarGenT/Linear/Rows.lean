import InvarGenT.Indexed.Arithmetic

namespace InvarGenT.Linear
open Indexed

/-- The inequality represented by a row is `0 ≤ constant + ∑ cᵢ xᵢ`. -/
structure Row where
  constant : Int
  terms : List (Name × Int)
deriving DecidableEq, Repr

namespace Row
variable (ρ : Val)

def dot : List (Name × Int) → Int
  | [] => 0
  | (x,c) :: ts => c * ρ x + dot ts

def eval (r : Row) := r.constant + dot ρ r.terms

def Holds (r : Row) := 0 ≤ r.eval ρ

def lit (n : Int) : Row := ⟨n,[]⟩
def var (x : Name) : Row := ⟨0,[(x,1)]⟩

@[simp] theorem eval_lit (n : Int) : (lit n).eval ρ = n := by simp [eval,lit,dot]
@[simp] theorem eval_var (x : Name) : (var x).eval ρ = ρ x := by simp [eval,var,dot]

/-- Insert in name order. Correctness of evaluation does not require
    the incoming list to be sorted or free of duplicate names. -/
def insert (x : Name) (c : Int) : List (Name × Int) → List (Name × Int)
  | [] => if c = 0 then [] else [(x,c)]
  | (y,d) :: ts =>
    if x = y then
      if c + d = 0 then ts else (x,c+d) :: ts
    else if x < y then
      if c = 0 then (y,d) :: ts else (x,c) :: (y,d) :: ts
    else (y,d) :: insert x c ts

theorem dot_insert (x : Name) (c : Int) (ts : List (Name × Int)) :
    dot ρ (insert x c ts) = c * ρ x + dot ρ ts := by
  induction ts with
  | nil => by_cases h : c = 0 <;> simp [insert,dot,h]
  | cons p ts ih =>
    obtain ⟨y,d⟩ := p
    rw [insert,dot]
    split
    · subst y
      split
      · rename_i h
        rw [← Int.add_assoc,← Int.add_mul,h]; simp
      · rw [dot,Int.add_mul,Int.add_assoc]
    · split
      · split
        · subst c; simp [dot]
        · rfl
      · rw [dot,ih]; omega

def merge (ys : List (Name × Int)) : List (Name × Int) → List (Name × Int)
  | [] => ys
  | (x,c) :: ts => insert x c (merge ys ts)

theorem dot_merge (ys xs : List (Name × Int)) :
    dot ρ (merge ys xs) = dot ρ xs + dot ρ ys := by
  induction xs with
  | nil => simp [dot,merge]
  | cons p ts ih =>
    obtain ⟨x,c⟩ := p
    rw [merge,dot_insert,ih,dot,Int.add_assoc]

def scaleTerms (m : Int) (ts : List (Name × Int)) :=
  ts.map (fun z => (z.1,m*z.2))

theorem dot_scaleTerms (m : Int) (ts : List (Name × Int)) :
    dot ρ (scaleTerms m ts) = m * dot ρ ts := by
  induction ts with
  | nil => simp [scaleTerms,dot]
  | cons p ts ih =>
    obtain ⟨x,c⟩ := p
    change dot ρ ((x,m*c) :: scaleTerms m ts) = _
    rw [dot,ih,dot,Int.mul_add,Int.mul_assoc]

def scale (m : Int) (r : Row) : Row :=
  if m = 0 then lit 0 else ⟨m * r.constant, scaleTerms m r.terms⟩

def add (a b : Row) : Row := ⟨a.constant + b.constant,merge b.terms a.terms⟩
def sub (a b : Row) : Row := a.add (b.scale (-1))
def negate (a : Row) : Row := (lit (-1)).sub a

@[simp] theorem eval_scale (a : Row) (m : Int) : (a.scale m).eval ρ = m * a.eval ρ := by
  unfold scale
  split
  · subst m; simp
  · simp [eval,dot_scaleTerms,Int.mul_add]

@[simp] theorem eval_add (a b : Row) : (a.add b).eval ρ = a.eval ρ + b.eval ρ := by
  simp only [eval,add,dot_merge]
  omega

@[simp] theorem eval_sub (a b : Row) : (a.sub b).eval ρ = a.eval ρ - b.eval ρ := by
  simp [sub,Int.sub_eq_add_neg]

@[simp] theorem eval_negate (a : Row) : a.negate.eval ρ = -1 - a.eval ρ := by
  simp [negate]

@[simp] theorem holds_negate (a : Row) : a.negate.Holds ρ ↔ ¬a.Holds ρ := by
  simp [Holds]
  omega

theorem add_holds {a b : Row} (ha : a.Holds ρ) (hb : b.Holds ρ) : (a.add b).Holds ρ := by
  rw [Holds,eval_add]; exact Int.add_nonneg ha hb

theorem scale_holds {a : Row} {m : Int} (h : 0 ≤ m) (ha : a.Holds ρ) : (a.scale m).Holds ρ := by
  rw [Holds,eval_scale]; exact Int.mul_nonneg h ha

end Row

abbrev Rows := List Row

def Satisfies (ρ : Val) (rs : Rows) := ∀ r ∈ rs, r.Holds ρ

@[simp] theorem cons_sat (ρ : Val) (r : Row) (rs : Rows) :
    Satisfies ρ (r :: rs) ↔ r.Holds ρ ∧ Satisfies ρ rs := List.forall_mem_cons

@[simp] theorem append_sat (ρ : Val) (rs ss : Rows) :
    Satisfies ρ (rs ++ ss) ↔ Satisfies ρ rs ∧ Satisfies ρ ss := List.forall_mem_append

end InvarGenT.Linear
