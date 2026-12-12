import InvarGenT.Progress.BandsRun

namespace InvarGenT.Progress.Envelope
open Indexed Runtime

theorem valid (t b : Int) : (dict t b).Closed where
  blocks := by intro _ _ h; cases h; rfl
  functions := by
    intro _ _ h
    cases h
    refine ⟨rfl,fun i => ⟨⟨rfl,fun _ => trivial⟩,?_,?_,?_⟩⟩
    · intro j
      simp only [only,rows,Code.erase,test]
      split
      · trivial
      · exact ⟨trivial,trivial⟩
    · intro j
      simp only [only,rows,Code.erase,test]
      split <;> trivial
    · simp only [only,rows,Code.erase]
      split <;> trivial

theorem mem (t b : Int) : (engine t b).Storage (dict t b).scope :=
  Table.storage _ (valid t b) noCalls

theorem service (t b : Int) :
    (engine t b).Services .single ((job t b).inv Linear.solve 0) noExternals := by
  refine ⟨Indexed.accurate Linear.trusted 0 ?_,fun _ _ _ _ _ bad => bad.elim,
    fun _ _ _ _ bad => bad.elim⟩
  intro v k fs h
  have observed : some packet.ctor = some k := (mem t b).known v k fs h
  exact ⟨packet,.head _,Option.some.inj observed⟩

theorem supplied (t b : Int) {n : Int} (hn : n ≤ 0) :
    Models (Has ((job t b).inv Linear.solve 0) noExternals (engine t b).heap)
      (input n) (global (job t b).globals) := by
  intro x u hu
  by_cases hx : x = 10
  · subst x
    obtain ⟨_,_,rfl⟩ := hu
    exact Has.close (.boolean true)
  by_cases hy : x = 11
  · subst x
    obtain ⟨_,_,rfl⟩ := hu
    exact Has.close (.boolean false)
  by_cases hz : x = 12
  · subst x
    obtain ⟨_,_,rfl⟩ := hu
    have block : (engine t b).heap (input n 12) =
        .block packet.ctor (fun _ => Address.integer n) := by
      exact (mem t b).block _ (fun _ => Address.integer n) rfl
    apply Has.close
    rw [block]
    refine .block (k := packet.ctor) (0 : Int) (fun _ => n) ⟨rfl,?_⟩
      (fun _ => Has.close (.integer n))
    intro p m
    obtain rfl := List.mem_singleton.mp m
    exact hn
  · simp [job,global,List.lookup,show (x == 10) = false by simpa using hx,
      show (x == 11) = false by simpa using hy,show (x == 12) = false by simpa using hz] at hu

theorem report (t b : Int) {n : Int} (hn : n ≤ 0) :
    Correct (engine t b).heap (engine t b).calls 4 (input n) (job t b).program (run t b n) := by
  apply Machine.run_sound (mem t b) (service t b)
  · exact ⟨trivial,(valid t b).functions 0 _ rfl,trivial,trivial⟩
  · exact ⟨_,_,_,supplied t b hn,linked Linear.trusted (typed t b) (fun _ => 0)⟩

/-- Whenever the screen rejects this family, the same packaged witness
    defeats all larger offsets. -/
theorem missing (t b : Int) (reject : Screen.accepts (job t b) Linear.solve 0 = false) :
    (engine t b).Misses (input (min 0 (t-1))) (job t b).program := by
  have hole : max 1 t < b := by
    simp only [Bool.eq_false_iff,ne_eq,accepts_iff] at reject
    omega
  have run' := gap t b hole
  have h := report t b (n := min 0 (t-1)) (by omega)
  rw [run'] at h
  refine ⟨h,4,?_⟩
  intro d le
  have stable := (engine t b).run_refines le (input (min 0 (t-1))) (job t b).program
  unfold run at run'
  rw [run'] at stable
  exact (stable.resolve_left (by intro eq; cases eq)).symm

end InvarGenT.Progress.Envelope
