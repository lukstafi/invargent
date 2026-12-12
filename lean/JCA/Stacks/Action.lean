import JCA.Stacks.Multiply
import JCA.Stacks.Reverse

namespace JCA.Stacks.Op
open Block Block.Phase
variable {A : Type} (c : Codec A)

def token (a : A) : Fin (c.base+1) := ⟨c.digit a,Nat.lt_succ_of_lt (c.small a)⟩

def guard : Op A → Counter.Move
  | .empty => .zero
  | _ => .stay

def start : Op A → Phase c.base
  | .pop _ => add 0
  | _ => drain

def stop : Op A → Phase c.base
  | .push _ => add 0
  | _ => drain

def rules : Op A → List (Counter.Edge (Phase c.base))
  | .push x => core (token c x)
  | .pop x => (core (token c x)).map Block.flip
  | _ => []

def pending : Op A → Phase c.base → Nat → Nat → Nat
  | .push x | .pop x => value (token c x)
  | .empty | .stay => fun _ n _ => n

theorem guard_eq (op : Op A) {n m} (step : op.guard.Step n m) : m = n := by
  cases op <;> simp [guard,Counter.Move.Step] at step <;> omega

theorem preserved (op : Op A) {x y} (step : Counter.Step (op.rules c) x y) :
    x.b = y.b ∧ op.pending c x.state x.a x.c = op.pending c y.state y.a y.c := by
  cases op with
  | empty | stay => simp [rules,Counter.Step] at step
  | push a => exact preserves (d := token c a) step
  | pop a =>
    have h := preserves (d := token c a) (reverse_step.mp step)
    exact ⟨h.1.symm,h.2.symm⟩

theorem path (op : Op A) {xs ys} (h : op.Step xs ys) (q : Nat) :
    op.guard.Step (c.pack xs) (c.pack xs) ∧
    Counter.Run (op.rules c) ⟨op.start c,c.pack xs,q,0⟩ ⟨op.stop c,c.pack ys,q,0⟩ := by
  cases op with
  | stay =>
    obtain rfl : ys = xs := h
    exact ⟨rfl,.refl _⟩
  | empty =>
    obtain ⟨rfl,rfl⟩ : xs = [] ∧ ys = [] := h
    exact ⟨⟨rfl,rfl⟩,.refl _⟩
  | push a =>
    obtain rfl : ys = a::xs := h
    exact ⟨rfl,Block.push (token c a) _ _⟩
  | pop a =>
    obtain rfl : xs = a::ys := h
    exact ⟨rfl,reverse (Block.push (token c a) _ _)⟩

/-- The entry test and conserved quantity suffice to recover the
    exact output stack, independently of any choices made inside. -/
theorem read (op : Op A) {xs : List A} {n : Nat}
    (checked : op.guard.Step (c.pack xs) (c.pack xs))
    (same : op.pending c (op.start c) (c.pack xs) 0 = op.pending c (op.stop c) n 0) :
    ∃ ys, op.Step xs ys ∧ c.pack ys = n := by
  cases op with
  | stay => exact ⟨xs,rfl,same⟩
  | empty =>
    obtain ⟨h,_⟩ : c.pack xs = 0 ∧ c.pack xs = 0 := checked
    exact ⟨xs,⟨(c.pack_zero _).mp h,(c.pack_zero _).mp h⟩,same⟩
  | push a => exact ⟨a::xs,rfl,same⟩
  | pop a =>
    obtain ⟨ys,e,t⟩ := c.top (xs := xs) (a := a) (n := n) same
    exact ⟨ys,e,t⟩

end JCA.Stacks.Op
