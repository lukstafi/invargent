import JCA.Stacks.Machine

namespace JCA.Stacks.Block

/-- Drain A into C. For every unit taken back from C, add the
    radix to A. Finally add the digit. The radix and the digit live
    in finite control. Register B stays untouched. -/
inductive Phase (b : Nat)
  | drain
  | scale
  | pump (j : Fin (b+1))
  | add (j : Fin (b+1))
  deriving DecidableEq, Repr

open Phase
variable {b : Nat}

def rise (f : Fin (b+1) → Phase b) (j : Fin b) : Counter.Edge (Phase b) :=
  ⟨f j.succ,f j.castSucc,.inc,.stay,.stay⟩

def core (d : Fin (b+1)) : List (Counter.Edge (Phase b)) :=
  [⟨drain,drain,.dec,.stay,.inc⟩,
   ⟨drain,scale,.zero,.stay,.stay⟩,
   ⟨scale,pump (Fin.last b),.stay,.stay,.dec⟩,
   ⟨pump 0,scale,.stay,.stay,.stay⟩,
   ⟨scale,add d,.stay,.stay,.zero⟩] ++
    (List.finRange b).map (rise pump) ++ (List.finRange b).map (rise add)

/-- Value of the active register on completion. This quantity
    is conserved on individual edges, in either direction. -/
def value (d : Fin (b+1)) : Phase b → Nat → Nat → Nat
  | drain, n, t => b*(n+t)+d.val
  | scale, n, t => n+b*t+d.val
  | pump j, n, t => n+b*t+j.val+d.val
  | add j, n, _ => n+j.val

def energy (d : Fin (b+1)) (x : Counter.Config (Phase b)) := value d x.state x.a x.c

theorem preserves {d : Fin (b+1)} {x y : Counter.Config (Phase b)}
    (h : Counter.Step (core d) x y) : x.b = y.b ∧ energy d x = energy d y := by
  obtain ⟨e,m,step⟩ := h
  simp only [core,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map] at m
  rcases m with ((rfl|rfl|rfl|rfl|rfl)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
  all_goals
    simp only [rise,Counter.Edge.Step,Counter.Move.Step] at step
    obtain ⟨a,c,hx,eq,hz⟩ := step
    refine ⟨eq.symm,?_⟩
    simp only [energy,a,c,value,Fin.val_last,Fin.val_zero,Fin.val_succ,Fin.coe_castSucc,
      hx,hz,Nat.mul_add,Nat.add_zero,Nat.mul_one,Nat.mul_zero] <;> omega

end JCA.Stacks.Block
