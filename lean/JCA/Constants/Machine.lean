import JCA.Constants.Meter

namespace JCA.Constants.Verifier
open DAG

variable {q l : Nat} {rank : Fin q → Nat}

def guardedCost (l : Nat) := bits l l + 1 + 1 + payloadCost l

def guardedRun (only : ∀ s, rank s = 0) (I : Query rank) (w : Bits)
    (size : I.width ≤ l) (hq : q ≤ l) :
    DAG.Run (fits (bits q I.n) w && bitCheck I.u I.F w) (guardedCost l) :=
  have hn : I.n ≤ l := by unfold Query.width at size; omega
  let guard := (fitsRun (bits q I.n) w).weaken (Nat.add_le_add_right (bits_mono hq hn) _)
  if e : guard.result then
    let run := payloadRun only I w size hq ((fits_iff ..).mp (guard.correct ▸ e))
    ⟨run.result,guard.ticks+1+run.ticks,by simp [← guard.correct,e,run.correct],
      Nat.add_le_add (Nat.add_le_add_right guard.bound _) run.bound⟩
  else
    ⟨false,guard.ticks+1,by simp [← guard.correct,e],
      Nat.le_trans (Nat.add_le_add_right guard.bound _) (Nat.le_add_right ..)⟩

def polynomial (l : Nat) := queryRate * (l+1) + 1 + guardedCost l

def machineRun (only : ∀ s, rank s = 0) (s w : Bits) :
    DAG.Run (machine rank s w) (polynomial (q+s.length)) :=
  let parse := readQuery rank s
  have lim := parse.limit (Nat.le_add_left s.length q)
  match e : parse.parsed with
  | some (I,[]) =>
    have eq : s = (query rank).pack I := by
      simpa using ((query rank).spec ..).mp (parse.correct.symm.trans e)
    have width : I.width ≤ s.length := eq.symm ▸ (query_bounds only I).1
    let run := guardedRun only I w (Nat.le_trans width (Nat.le_add_left _ q))
      (Nat.le_add_right ..)
    ⟨run.result,parse.ticks+1+run.ticks,by
      simp only [machine,Codec.exactly,← parse.correct,e]
      exact run.correct,
      Nat.add_le_add (Nat.add_le_add_right lim _) run.bound⟩
  | none | some (_, _::_) =>
    ⟨false,parse.ticks+1,by simp [machine,Codec.exactly,← parse.correct,e],
      Nat.le_trans (Nat.add_le_add_right lim _) (Nat.le_add_right ..)⟩

def execute (only : ∀ s, rank s = 0) (s w : Bits) : Bool × Nat :=
  let run := machineRun only s w
  (run.result,run.ticks)

/-- The cost covers both parsers even for malformed inputs. The length
    guard rejects oversized witnesses before parsing the payload. -/
theorem polynomial_verifier (only : ∀ s, rank s = 0) (A : Alphabet rank) (s : Bits) :
    (∀ w, (execute only s w).1 = machine rank s w ∧
      (execute only s w).2 ≤ polynomial (q+s.length)) ∧
    (Language rank s ↔
      ∃ w : Bits, w.length ≤ bits q s.length ∧ (execute only s w).1) := by
  refine ⟨fun w => ⟨(machineRun only s w).correct,(machineRun only s w).bound⟩,?_⟩
  have eq (w) : (execute only s w).1 = machine rank s w := (machineRun only s w).correct
  simp only [eq]
  exact language_iff only A s

end JCA.Constants.Verifier
