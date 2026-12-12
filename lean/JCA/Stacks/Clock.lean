import JCA.Stacks.Action
import JCA.Stacks.Path

namespace JCA.Stacks

namespace Block
variable {b : Nat}

/-- The number of remaining instructions in a push, before leaving
    its block. A path in the reverse direction increases it by one. -/
def remaining (d : Fin (b+1)) : Phase b → Nat → Nat → Nat
  | .drain, a, t => a + (b+2)*(t+a) + 2 + d.val
  | .scale, _, t => (b+2)*t + 1 + d.val
  | .pump j, _, t => (b+2)*t + j.val + 2 + d.val
  | .add j, _, _ => j.val

theorem tick {d : Fin (b+1)} {x y : Counter.Config (Phase b)}
    (h : Counter.Step (core d) x y) :
    remaining d x.state x.a x.c = remaining d y.state y.a y.c + 1 := by
  obtain ⟨e,m,step⟩ := h
  simp only [core,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at m
  rcases m with ((rfl|rfl|rfl|rfl|rfl)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  all_goals
    simp only [rise,Counter.Edge.Step,Counter.Move.Step] at step
    obtain ⟨a,c,hx,_,hz⟩ := step
    simp only [a,c,remaining,Fin.val_last,Fin.val_zero,Fin.val_succ,Fin.coe_castSucc,
      hx,hz,Nat.mul_add,Nat.add_zero,Nat.mul_one,Nat.mul_zero] <;> omega

end Block

namespace Op
variable {A : Type} (c : Codec A)

def clock : Op A → Block.Phase c.base → Nat → Nat → Int
  | .push x, p, a, t => Block.remaining (token c x) p a t
  | .pop x, p, a, t => -(Block.remaining (token c x) p a t : Int)
  | _, _, _, _ => 0

theorem tick (op : Op A) {x y} (h : Counter.Step (op.rules c) x y) :
    op.clock c x.state x.a x.c = op.clock c y.state y.a y.c + 1 := by
  cases op with
  | empty | stay => simp [rules,Counter.Step] at h
  | push a =>
    have := Block.tick (d := token c a) h
    simp only [clock]
    omega
  | pop a =>
    have := Block.tick (d := token c a) (Block.reverse_step.mp h)
    simp only [clock]
    omega

theorem elapsed (op : Op A) {k x y} (h : Path (Counter.Step (op.rules c)) k x y) :
    op.clock c x.state x.a x.c = op.clock c y.state y.a y.c + k := by
  induction h with
  | refl => simp
  | cons s _ ih => rw [tick c op s,ih]; omega

/-- Count entry and exit as well as internal instructions. The
    multiplicand is the code of the shorter active stack. -/
def cost : Op A → Nat → Nat → Nat
  | .push x, i, _ => (c.base+3)*i + 4 + c.digit x
  | .pop x, _, j => (c.base+3)*j + 4 + c.digit x
  | _, _, _ => 2

theorem cost_eq (op : Op A) (i j : Nat) :
    (op.cost c i j : Int) =
      op.clock c (op.start c) i 0 - op.clock c (op.stop c) j 0 + 2 := by
  cases op <;> simp [cost,clock,start,stop,Block.remaining,token,Nat.add_mul] <;> omega

theorem cost_low (op : Op A) (i j : Nat) : 2 ≤ op.cost c i j := by
  cases op <;> simp [cost] <;> omega

end Op
end JCA.Stacks
