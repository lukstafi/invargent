import InvarGenT.Shared.Circular

namespace InvarGenT.Runtime

theorem Reaches.trans {V : Type} {heap : Heap V} {calls : Calls V} {δ ρ η e f g}
    (left : Reaches heap calls δ e ρ f) (right : Reaches heap calls ρ f η g) :
    Reaches heap calls δ e η g := by
  induction right with
  | here => exact left
  | next _ visit ih => exact .next ih visit

namespace Shared.Run
variable (d : Run) {n : Int}

/-- The first successor above the base visits the consumer. -/
theorem descend {i : Nat} {ρ : Store Addr} {f a}
    (fn : Eval d.heap noCalls ρ f (.partialAt n))
    (arg : Eval d.heap noCalls ρ a (.nat (i+1))) :
    Reaches d.heap noCalls ρ (.app f a) (recStep n 0) d.step := by
  induction i generalizing ρ f a with
  | zero =>
    have get : d.heap (.partialAt n) = .closure (sized n) d.inner := rfl
    unfold inner at get
    exact .next .here (.arm 1 fn arg get (d.step_match 0)
      (.inr ⟨rfl,fun j => Fin.elim0 j⟩))
  | succ i ih =>
    have get : d.heap (.partialAt n) = .closure (sized n) d.inner := rfl
    unfold inner at get
    have go : Reaches d.heap noCalls ρ (.app f a) (recStep n (i+1)) d.step :=
      .next .here (.arm 1 fn arg get (d.step_match _)
        (.inr ⟨rfl,fun j => Fin.elim0 j⟩))
    have down : Reaches d.heap noCalls (recStep n (i+1)) prior (recStep n 0) d.step :=
      ih (d.first (.var 0) (.var 1)) (.var 2)
    exact (go.next (.direct .rhs)).trans down

theorem check_base (n : Int) (i : Nat) :
    Reaches d.heap noCalls store (d.program n (numeral (i+1))) (guardEnv n 0 d.base) d.consume := by
  have path : Reaches d.heap noCalls recEnv (invoke n (numeral (i+1))) (recStep n 0) d.step :=
    d.descend (d.first (.var 0) (.lit rfl)) (d.numeral_eval _ (i+1))
  have start : Reaches d.heap noCalls store (d.program n (numeral (i+1))) recEnv
      (invoke n (numeral (i+1))) := .next .here (.recBody (v := Addr.fn) (.closure rfl))
  have run : Eval d.heap noCalls (recStep n 0) prior (.packet d.base) :=
    d.base_eval (d.first (.var 0) (.var 1)) (.var 2)
  exact (start.trans path).next (.opening run (d.retrieve _))

theorem fail (band : 1 ≤ d.base ∧ d.base ≤ n) (i : Nat) :
    Reaches d.heap noCalls store (d.program n (numeral (i+1)))
      ((guardEnv n 0 d.base).extend []) .reject := by
  have get : d.heap (.guard n 0 d.base) = .closure (guardEnv n 0 d.base) d.inspect := rfl
  have guard : Eval d.heap noCalls (guardEnv n 0 d.base) d.inspect (.guard n 0 d.base) :=
    .closure get
  unfold inspect at get
  refine (d.check_base n i).next (.arm 0 guard (.var 3) get (.wild _) (.inr ⟨rfl,?_⟩))
  intro j
  have : j.val < 2 := j.isLt
  have cases : j = ⟨0,by decide⟩ ∨ j = ⟨1,by decide⟩ := by simp [Fin.ext_iff]; omega
  rcases cases with eq | eq <;> subst j
  · exact ⟨.num 1,_,1,d.base,.lit rfl,.var 3,rfl,rfl,band.1⟩
  · exact ⟨_,_,d.base,n,.var 3,.var 1,rfl,rfl,band.2⟩

theorem reaches_reject (width : 6 ≤ n) (i : Nat) :
    Reaches circular.heap noCalls store (circular.program n (numeral (i+1)))
      ((guardEnv n 0 3).extend []) .reject :=
  circular.fail (by change 1 ≤ (3 : Int) ∧ 3 ≤ n; omega) i

theorem untypable (width : 6 ≤ n) (i : Nat) (mode c t) :
    ¬ Judgment weak mode c emptyEnv (circular.program n (numeral (i+1))) t := by
  intro deriv
  have legal : ContractAt mode weak noExt circular.heap noCalls :=
    fun _ _ _ _ _ bad => bad.elim
  exact Runtime.safety (fun _ _ _ => trivial) legal ⟨_,_,_,fun _ _ bad => bad.elim,deriv⟩
    (reaches_reject width i) .reject

end Shared.Run
end InvarGenT.Runtime
