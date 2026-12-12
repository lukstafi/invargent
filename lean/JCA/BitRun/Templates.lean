import JCA.BitRun.Arithmetic
import JCA.Front.Stream

namespace JCA.BitRun.Emit
open DAG Unary Unary.CNF Unary.Guarded Words.ThreeSAT
variable {A X B : Type}

/-- Delay both indices. Passing a list expression as an implicit
    argument of a partially applied emitter can evaluate that list
    under strict evaluation, even if it is used only in a proof. -/
structure Delayed {V : Type} (xs : Unit → List V) (n : Unit → Nat) where
  run : ∀ t, DAG.Run (xs () ++ t) (n ())

abbrev Feed {V : Type} (xs : List V) (n : Nat) :=
  Delayed (fun _ => xs) (fun _ => n)

variable {V : Type} {n : Nat}

section
variable {m k : Unit → Nat} {xs ys : Unit → List V}

@[noinline] def castFeed (s : Delayed xs k) (eq : xs () = ys ()) : Delayed ys k :=
  ⟨fun t => (s.run t).change (congrArg (· ++ t) eq)⟩

@[noinline] def append (s : Delayed xs m) (t : Delayed ys k) : Feed (xs () ++ ys ()) (k () + m ()) :=
  ⟨fun tail =>
    let r := t.run tail
    let l := s.run r.result
    ⟨l.result,r.ticks+l.ticks,by rw [l.correct,r.correct,List.append_assoc],
      Nat.add_le_add r.bound l.bound⟩⟩

@[noinline] def visit (s : Delayed xs m) : Feed (xs ()) (m () + 1) := ⟨fun tail => (s.run tail).visit⟩
@[noinline] def weaken (s : Delayed xs m) (le : m () ≤ k ()) : Delayed xs k := ⟨fun tail => (s.run tail).weaken le⟩
@[inline] def finish (s : Delayed xs m) : DAG.Run (xs ()) (m ()) := (s.run []).change (List.append_nil _)

end

def nil : Feed ([] : List V) 1 := ⟨fun t => Run.unit t⟩

/-- A countdown emits bits directly. The output is in ascending order
    since the highest-index block goes on the tail first. -/
def bits (f : Nat → Formula V) (step : ∀ i, Feed (f i) n) :
    (W : Nat) → Feed (perBit W f) (scanCost W n)
  | 0 => weaken nil (by simp [scanCost])
  | W+1 =>
    weaken (visit (castFeed (ys := fun _ => perBit (W+1) f) (append (bits f step W) (step W)) (by
      simp [perBit,List.range_succ]))) (by rw [scan_succ]; omega)

/-- A clause cell costs 24 ticks. This covers three wire references
    with tags, index tests and Boolean operations, three signed pairs,
    two pairing constructors and a list cell. Suffixes are references.
    The only operations used by the truth tables are specified below. -/
private def clause (c : Clause V) : Feed [c] 24 :=
  ⟨fun t => ⟨c :: t,24,rfl,Nat.le_refl _⟩⟩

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
