import InvarGenT.Progress.Automatic

namespace InvarGenT.Progress.Automatic
open Indexed Screen Runtime Outcome Symbolic

variable (j : Job) (solve : Solver) (n : Nat)

/-- Jobs without inputs need neither a caller-supplied store nor a
    hand-written table. A false coverage bit is a warning. -/
def runnable :=
  j.globals.isEmpty && distinct j.signature &&
    registers j.signature j.defs j.main && j.check solve n

def inspect (d : Nat) : Option (Bool × Outcome Address) :=
  if runnable j solve n then some (screen j solve n,execute j blank d) else none

def preview (d : Nat) : Option (Bool × Outcome Mark) := do
  let (total,out) ← inspect j solve n d
  pure (total,out >>= fun v => .value (v []))

def Result (v : Address) :=
  Eval (engine j).heap (engine j).calls blank j.program v ∧
    ∀ ρ, Has (j.inv solve n) noExternals (engine j).heap v (j.expected.eval ρ)

def Report (d : Nat) (total : Bool) :=
  Reports (Result j solve n) (Depth (engine j).heap (engine j).calls d blank j.program)
    (total = false ∧ Exposed (engine j).heap (engine j).calls blank j.program)

variable {j solve n}

theorem report {d total out} (trust : Trusted solve) (ok : inspect j solve n d = some (total,out)) :
    Report j solve n d total out := by
  rw [inspect] at ok
  split at ok
  case isFalse => contradiction
  rename_i h
  cases ok
  simp only [runnable,Bool.and_eq_true,List.isEmpty_iff] at h
  obtain ⟨⟨⟨localOnly,separated⟩,reg⟩,checked⟩ := h
  have source := registers_ok checked reg
  have num := numbered (j := j) source separated
  obtain ⟨cl,known,dom⟩ := tables source num
  have mem : (engine j).Storage (dict j).scope := Table.storage _ cl noCalls
  have registered : Covered (engine j).heap (declared j.signature) :=
    fun _ k _ eq => (dom k).mp (cl.covered _ _ _ eq)
  have svc : (engine j).Services .single (j.inv solve n) noExternals :=
    ⟨Indexed.accurate trust n registered,fun _ _ _ _ _ bad => bad.elim,fun _ _ _ _ bad => bad.elim⟩
  have env : Models (Has (j.inv solve n) noExternals (engine j).heap) blank
      (global j.globals) := by
    rw [localOnly]
    exact fun _ _ absurd => absurd.elim
  have ready : ReadyAt .single (j.inv solve n) noExternals (engine j).heap blank j.program :=
    ⟨_,_,_,env,linked trust checked (fun _ => 0)⟩
  apply Reports.map (Machine.run_sound mem svc d known ready)
  · exact fun v ev => ⟨ev,j.preserves trust checked registered svc.contract env ev⟩
  · exact id
  · intro gap
    refine ⟨?_,gap⟩
    cases eq : screen j solve n with
    | false => rfl
    | true =>
      have valid : Coverage.Valid ⟨declared j.signature,j.inv solve n⟩
          (Has (j.inv solve n) noExternals (engine j).heap) (engine j).heap :=
        ⟨registered,svc.accurate,fun _ _ _ => closures (screen_ok eq) (index j)⟩
      have covered := Coverage.exhaustive valid svc.accurate svc.contract ready (screen_ok eq)
      exact (covered.excludes gap).elim

end InvarGenT.Progress.Automatic
