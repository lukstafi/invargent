import InvarGenT.Progress.Spine

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

abbrev Env := Store Address

def applyTo (x y : Name) := Expr.app (.app (.var 0) (.var x)) (.var y)

def Bound (saved ρ : Env) :=
  machine.heap (ρ 0) = .closure saved body.erase ∧ ρ 0 = saved 0

def stepEnv (saved : Env) (h t : Address) : Env := saved.extend [(1,h),(2,t)]

variable {saved ρ : Env} {x y : Name} {h t : Address}

theorem nil_case (d : Nat) (closed : Bound saved ρ)
    (arg : machine.heap (ρ x) = .block nil.ctor Fin.elim0) :
    machine.run (d+2) ρ (.app (.var 0) (.var x)) = .value (machine.closure saved afterNil) := by
  change machine.dispatch (machine.run (d+1)) (ρ 0) (ρ x) = _
  rw [Machine.dispatch,closed.1]
  simp only [body,Code.erase,Outcome.first,Machine.attempt,Fin.val_zero,Fin.val_succ,
    if_true,if_false,Nat.zero_add,Nat.one_ne_zero,Arm.erase,Decl.pattern,Machine.probe,Machine.unpack,arg]
  rfl

theorem cons_case (d : Nat) (closed : Bound saved ρ)
    (arg : machine.heap (ρ x) = .block cons.ctor (pair h t)) :
    machine.run (d+2) ρ (.app (.var 0) (.var x)) =
      .value (machine.closure (stepEnv saved h t) afterCons) := by
  change machine.dispatch (machine.run (d+1)) (ρ 0) (ρ x) = _
  rw [Machine.dispatch,closed.1]
  simp only [body,Code.erase,Outcome.first,Machine.attempt,Fin.val_zero,Fin.val_succ,
    if_true,if_false,Nat.zero_add,Nat.one_ne_zero,Arm.erase,Decl.pattern,Machine.probe,Machine.unpack,arg]
  rfl

end InvarGenT.Progress.Lists

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

variable {saved ρ : Env} {x y : Name} {h t : Address}

theorem continue_at (d : Nat) (ρ : Env) (v : Address) (e : Code)
    (known : dict.scope.admits (receive e).erase) :
    machine.dispatch (machine.run d) (machine.closure ρ (receive e).erase) v =
    machine.run d (ρ.extend [(3,v)]) e.erase := by
  rw [Machine.dispatch,mem.closure ρ (receive e).erase known.1]
  simp only [receive,Code.erase,Arm.erase,Machine.attempt,Machine.probe,Outcome.first,bind,Outcome.thenRun]
  cases machine.run d (ρ.extend [(3,v)]) e.erase <;> rfl

theorem invoke (d : Nat) (x y : Name) (ρ : Env) :
    machine.run (d+1) ρ (applyTo x y) =
      (machine.run d ρ (.app (.var 0) (.var x)) >>= fun f =>
       machine.run d ρ (.var y) >>= fun v => machine.dispatch (machine.run d) f v) := rfl

theorem base_case (d : Nat) (closed : Bound saved ρ)
    (arg : machine.heap (ρ x) = .block nil.ctor Fin.elim0) :
    machine.run (d+3) ρ (applyTo x y) = .value (ρ y) := by
  rw [invoke,nil_case _ closed arg]
  change machine.dispatch (machine.run (d+2)) (machine.closure saved afterNil) (ρ y) = _
  rw [afterNil,continue_at _ _ _ _ nil_fn]
  rfl

def inside (saved : Env) (h t v : Address) : Env :=
  (stepEnv saved h t).extend [(3,v)]

theorem recursive_case (d : Nat) (closed : Bound saved ρ)
    (arg : machine.heap (ρ x) = .block cons.ctor (pair h t)) :
    machine.run (d+3) ρ (applyTo x y) =
      (machine.run (d+1) (inside saved h t (ρ y)) (applyTo 2 3) >>= fun u =>
        .value (prepend h u)) := by
  rw [invoke,cons_case _ closed arg]
  change machine.dispatch (machine.run (d+2))
    (machine.closure (stepEnv saved h t) afterCons) (ρ y) = _
  rw [afterCons,continue_at _ _ _ _ cons_fn]
  let δ := inside saved h t (ρ y)
  change (Outcome.collect (n := 2) (fun i =>
    machine.run (d+1) δ (if i.val = 0 then Code.var 1 [] else call).erase) >>= fun fields =>
    .value (machine.block cons.ctor fields)) = _
  simp only [Outcome.collect,Fin.val_zero,Fin.val_succ,Nat.zero_add,if_true,Nat.one_ne_zero,if_false]
  change (_ >>= _) = (machine.run (d+1) δ call.erase >>= _)
  cases machine.run (d+1) δ call.erase <;> rfl

end InvarGenT.Progress.Lists
