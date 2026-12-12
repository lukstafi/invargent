import InvarGenT.Shared.Heap

namespace InvarGenT.Runtime.Shared.Run
variable (d : Run) {ρ : Store Addr} {f a : Expr} {n : Int}

theorem fallback (n i r) :
    Eval d.heap noCalls (guardEnv n i r) d.consume (.packet (-5)) := by
  have get : d.heap (.guard n i r) = .closure (guardEnv n i r) d.inspect := rfl
  have build : Eval d.heap noCalls (guardEnv n i r) d.inspect (.guard n i r) :=
    .closure get
  unfold inspect at get
  exact .apply (m := arity) 1 (u := Fin.elim0) (w := Fin.elim0)
    (s := Fin.elim0) (t := Fin.elim0) build (.var 3) get (.wild _)
    (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (d.pack_eval _ _)

theorem base_eval (fn : Eval d.heap noCalls ρ f (.partialAt n))
    (arg : Eval d.heap noCalls ρ a (.nat 0)) :
    Eval d.heap noCalls ρ (.app f a) (.packet d.base) := by
  have get : d.heap (.partialAt n) = .closure (sized n) d.inner := rfl
  unfold inner at get
  exact .unguarded 0 fn arg get d.base_match (d.pack_eval _ _)

def output : Nat → Int
  | 0 => d.base
  | _+1 => -5

theorem evaluate {i} (fn : Eval d.heap noCalls ρ f (.partialAt n))
    (arg : Eval d.heap noCalls ρ a (.nat i)) :
    Eval d.heap noCalls ρ (.app f a) (.packet (d.output i)) := by
  induction i generalizing ρ f a with
  | zero => exact d.base_eval fn arg
  | succ i ih =>
    have get : d.heap (.partialAt n) = .closure (sized n) d.inner := rfl
    unfold inner at get
    have recursive : Eval d.heap noCalls (recStep n i) prior (.packet (d.output i)) :=
      ih (d.first (.var 0) (.var 1)) (.var 2)
    exact .unguarded 1 fn arg get (d.step_match i)
      (.letIn recursive (d.retrieve _) (d.fallback n i _))

theorem execution (n i) :
    Eval d.heap noCalls store (d.program n (numeral i)) (.packet (d.output i)) :=
  .letRec (u := .fn) (.closure rfl) (d.evaluate (d.first (.var 0) (.lit rfl)) (d.numeral_eval _ i))

theorem staged_execution (n i) :
    Eval staged.heap noCalls store (staged.program n (numeral i)) (.packet (-5)) := by
  have h := staged.execution n i
  cases i <;> exact h

theorem safe {V : Type} {h : Heap V} {δ η : Store V} {calls : Calls V} {ext : External}
    (prims : ContractAt .shared weak ext h calls) (n : Int) (width : 6 ≤ n)
    (i : Nat) {e} (path : Reaches h calls δ (staged.program n (numeral i)) η e) :
    ¬FailureAt .shared ext weak h calls η e := by
  have ok : staged.domain n 1 := ⟨width,by unfold OpeningClosure.stagedDomain; omega⟩
  exact Runtime.safety (fun _ _ _ => trivial) prims
    ⟨emptyEnv,_,_,fun _ _ bad => bad.elim,staged_program weak emptyEnv ok (numeral_typed _)⟩ path

end InvarGenT.Runtime.Shared.Run
