import JCA.Unary.Arithmetic
import JCA.Words.ThreeSAT

namespace JCA.Unary.CNF
open JCA.Words.ThreeSAT Binary
variable {V : Type}

def Models (v : V → Bool) (cs : Formula V) := ∀ c ∈ cs, SatAt v c

@[simp] theorem empty (v : V → Bool) : Models v [] := by simp [Models]

@[simp] theorem combined (v : V → Bool) (cs ds : Formula V) :
    Models v (cs ++ ds) ↔ Models v cs ∧ Models v ds := by
  simp only [Models,List.forall_mem_append]

def pin (x : V) (b : Bool) : Formula V := [((x,b),(x,b),(x,b))]

def equal (x y : V) : Formula V :=
  [((x,false),(y,true),(y,true)), ((x,true),(y,false),(y,false))]

@[simp] theorem pinned (v : V → Bool) (x b) : Models v (pin x b) ↔ v x = b := by
  simp [Models,pin,SatAt,TrueAt]

@[simp] theorem equals (v : V → Bool) (x y) : Models v (equal x y) ↔ v x = v y := by
  cases a : v x <;> cases b : v y <;> simp [Models,equal,SatAt,TrueAt,a,b]

/-- An implication for each row of the two-input truth table. -/
def gate (f : Bool → Bool → Bool) (x y z : V) : Formula V :=
  let clause := fun a b => ((x,!a),(y,!b),(z,f a b))
  [clause false false, clause false true, clause true false, clause true true]

@[simp] theorem output (v : V → Bool) (f : Bool → Bool → Bool) (x y z : V) :
    Models v (gate f x y z) ↔ v z = f (v x) (v y) := by
  cases a : v x <;> cases b : v y <;> simp [Models,gate,SatAt,TrueAt,a,b]

/-- p records propagation, g generation, and r a propagated carry.
    Each stage contributes twenty clauses. -/
def stage (x y c p g r z next : V) : Formula V :=
  gate (· ^^ ·) x y p ++ gate (· && ·) x y g ++ gate (· && ·) p c r ++
  gate (· ^^ ·) p c z ++ gate (· || ·) g r next

theorem outputs {v : V → Bool} {x y c p g r z next}
    (h : Models v (stage x y c p g r z next)) :
    v z = parity (v x) (v y) (v c) ∧ v next = majority (v x) (v y) (v c) := by
  simp only [stage,combined,output] at h
  obtain ⟨⟨⟨⟨prop,gen⟩,relay⟩,sum⟩,final⟩ := h
  simp only [sum,final,relay,gen,prop,parity,majority,and_self]

def perBit (W : Nat) (part : Nat → Formula V) := (List.range W).flatMap part

@[simp] theorem indexed (v : V → Bool) (W : Nat) (part : Nat → Formula V) :
    Models v (perBit W part) ↔ ∀ i, i < W → Models v (part i) := by
  constructor
  · intro h i hi c mem
    exact h c (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,mem⟩)
  · intro h c mem
    obtain ⟨i,lt,m⟩ := List.mem_flatMap.mp mem
    exact h _ (List.mem_range.mp lt) c m

theorem perBit_size (W : Nat) (part : Nat → Formula V) {size : Nat}
    (all : ∀ i, (part i).length = size) : (perBit W part).length = size * W := by
  induction W with
  | zero => simp [perBit]
  | succ W ih =>
    unfold perBit at *
    rw [List.range_succ,List.flatMap_append,List.length_append,ih]
    simp [all,Nat.mul_succ]

end JCA.Unary.CNF
