import InvarGenT.Progress.Chosen

namespace InvarGenT.Progress.Decision
open Runtime Indexed Indexed.Sign

theorem scope : dictionary.scope.admits classify.erase := by
  refine ⟨rfl,fun i => ⟨trivial,?_,?_,?_⟩⟩
  · intro j
    simp only [classify,Code.erase]
    split <;> trivial
  · intro j
    simp only [classify,Code.erase]
    split <;> trivial
  · simp only [classify,Code.erase]
    split <;> exact ⟨rfl,fun _ => trivial⟩

theorem use : dictionary.scope.admits (client key).body.erase :=
  ⟨rfl,fun _ => ⟨trivial,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    ⟨rfl,fun _ => trivial⟩,⟨trivial,trivial⟩,trivial,trivial,trivial,trivial,trivial⟩⟩

theorem closed : dictionary.Closed where
  blocks := by intro i k h; cases h; rfl
  functions := by
    intro i e h
    cases i
    · cases h; exact scope
    · cases h; exact use

theorem mem : engine.Storage dictionary.scope := Table.storage _ closed noCalls

theorem services (x : Int) :
    engine.Services .single ((test x key).inv Linear.piecewise 0) noExternals := by
  refine ⟨Indexed.accurate Linear.piecewise_trusted 0 ?_,fun _ _ _ _ _ bad => bad.elim,
    fun _ _ _ _ bad => bad.elim⟩
  intro v k fs h
  have observed : some packet.ctor = some k := mem.known v k fs h
  exact ⟨packet,.head _,Option.some.inj observed⟩

theorem typed_result (x : Int) :
    Eval engine.heap engine.calls blank (test x key).program (engine.integer 0) ∧
    Has (invariant []) noExternals engine.heap (engine.integer 0) (.int 0) := by
  have known : dictionary.scope.admits (test x key).program :=
    ⟨trivial,scope,trivial,use,trivial,trivial⟩
  have env : Models (Has ((test x key).inv Linear.piecewise 0) noExternals engine.heap)
      blank (global (test x key).globals) := fun _ _ h => h.elim
  have h := Machine.returned mem (services x) known env
    (linked Linear.piecewise_trusted (checked x) (fun _ => 0)) (thresholds x key).1
  simp only [Job.inv,show (test x key).signature = [packet] from rfl,labels] at h
  exact h

def chosen (x : Int) :=
  engine.run 3 (localEnv x) code >>= fun v => engine.read (Address.child v 0)

theorem selected (x : Int) :
    chosen x = .value (key.value (fun _ => x)) := by
  rw [chosen,(branches x).1]
  rfl

/-- Moving the tie changes the specified package. Erasure still executes
    the same client, so an unchanged answer does not validate the annotation. -/
theorem tie :
    evaluate 0 key ∧ evaluate 0 flipped = false ∧
    chosen 0 = .value 1 ∧ chosen 0 ≠ .value (flipped.value (fun _ => 0)) ∧
    output 7 0 key = .value 0 ∧ output 7 0 flipped = .value 0 :=
  ⟨accepted 0,misplaced 0,rfl,by decide,rfl,rfl⟩

end InvarGenT.Progress.Decision
