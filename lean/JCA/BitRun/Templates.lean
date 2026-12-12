import JCA.BitRun.Arithmetic
import JCA.Front.Stream

namespace JCA.BitRun.Emit
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

abbrev Feed {V : Type} (xs : List V) (n : Nat) := Front.Stream xs n

variable {V : Type} {m n : Nat} {xs ys : List V}

def castFeed (s : Feed xs n) (eq : xs = ys) : Feed ys n :=
  fun t => (s t).change (congrArg (· ++ t) eq)

def append (s : Feed xs m) (t : Feed ys n) := Front.Stream.append s t
def visit (s : Feed xs m) := Front.Stream.visit s
def weaken (s : Feed xs m) (le : m ≤ n) := Front.Stream.weaken s le

/-- A countdown emits bits directly. The output is in ascending order
    since the highest-index block goes on the tail first. -/
def bits (f : Nat → Formula V) (step : ∀ i, Feed (f i) n) :
    (W : Nat) → Feed (perBit W f) (scanCost W n)
  | 0 => weaken Front.Stream.nil (by simp [scanCost])
  | W+1 =>
    weaken (visit (castFeed (append (bits f step W) (step W)) (by
      simp [perBit,List.range_succ]))) (by rw [scan_succ]; omega)

/-- A clause cell costs 24 ticks. This covers three wire references
    with tags, index tests and Boolean operations, three signed pairs,
    two pairing constructors and a list cell. Suffixes are references.
    The only operations used by the truth tables are specified below. -/
private def clause (c : Clause V) : Feed [c] 24 := fun t =>
  ⟨c :: t,24,rfl,Nat.le_refl _⟩

inductive Op
  | xor | and | or | select (b : Bool)

def Op.eval : Op → Bool → Bool → Bool
  | .xor => (· ^^ ·)
  | .and => (· && ·)
  | .or => (· || ·)
  | .select b => fun x y => (x == b) || y

def truth (op : Op) (x y z : V) : Feed (gate op.eval x y z) 96 :=
  let emit := fun a b => clause ((x,!a),(y,!b),(z,op.eval a b))
  append (emit false false) (append (emit false true) (append (emit true false) (emit true true)))

def force (x : V) (b : Bool) : Feed (pin x b) 24 := clause ((x,b),(x,b),(x,b))

def condition (l : Literal V) (x y : V) : Feed (equalIf l x y) 48 :=
  append (clause ((l.1,!l.2),(x,false),(y,true))) (clause ((l.1,!l.2),(x,true),(y,false)))

def stageRun (x y c p g r z next : V) : Feed (stage x y c p g r z next) 480 :=
  append (append (append (append (truth .xor x y p) (truth .and x y g))
    (truth .and p c r)) (truth .xor p c z)) (truth .or g r next)

/-- Count the arithmetic selector once. Computing an arbitrary digit
    of 1 by repeated division would visit all less significant bits. -/
def atom : (A ⊕ X) → Nat → Wire A X
  | .inl _, i => .fixed (decide (i = 0))
  | .inr x, i => .input x i

theorem atom_eq (z : A ⊕ X) (i : Nat) : atom z i = atomBit z i := by
  have zero (j : Nat) : Binary.digits 0 j = false := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih
  cases z with
  | inr => rfl
  | inl =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Wire.fixed (zero i).symm

end JCA.BitRun.Emit
