import JCA.DAG.Language
import JCA.DAG.Readers

namespace JCA.DAG
open Certificate

theorem ReadRun.limit {α : Type} {f : Parse α} {s : Bits} {k n : Nat}
    (run : ReadRun f k s) (len : s.length ≤ n) : run.ticks ≤ k * (n+1) :=
  Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans run.bound
    (Nat.mul_le_mul_left k (Nat.add_le_add_right len _)))

def fitsRun : (n : Nat) → (w : Bits) → Run (fits n w) (n+1)
  | n, [] => (Run.unit true).change (by simp [fits]) |>.weaken (by omega)
  | 0, _::_ => Run.unit false
  | n+1, _::w => (fitsRun n w).visit

/-- Charge for the variable enumeration, a strategy domain per root,
    the joined domain and its pairs, and relabeling both edge lists. -/
def setupCost (n m k d c : Nat) := n + n*k + (m+k) + (m+k)^2 + d + c

theorem setup_mono {n m k d c n' m' k' d' c' : Nat}
    (hn : n ≤ n') (hm : m ≤ m') (hk : k ≤ k') (hd : d ≤ d') (hc : c ≤ c') :
    setupCost n m k d c ≤ setupCost n' m' k' d' c' := by
  simp only [setupCost]
  repeat' first | assumption | apply Nat.add_le_add | apply Nat.mul_le_mul | apply Nat.pow_le_pow_left

variable {q n m k r : Nat} {rank : Fin q → Nat}

def afterParse (n m d c r K : Nat) := setupCost n m K d c + checkCost n m K d c r

def witnessCost (q n m d c r K : Nat) :=
  Reader.witnessRate * (maxBits q n K r + 1) + 1 + afterParse n m d c r K

def witnessRun (arity : ∀ g, rank g ≤ r) (u : Mask n) (P : Problem rank n m)
    (K : Nat) (w : Bits) (len : w.length ≤ maxBits q n K r) :
    Run (bitCheck u P K w) (witnessCost q n m P.assumptions.length P.goals.length r K) :=
  let parse := Reader.witness rank n K w
  have lim := parse.limit len
  match e : parse.parsed with
  | some (B,[]) =>
    let run := checkRun arity u P B.2
    let setup := setupCost n m B.1.val P.assumptions.length P.goals.length
    have le := Nat.le_of_lt_succ B.1.isLt
    ⟨run.result,parse.ticks+1+(setup+run.ticks),
      by simp [bitCheck,← parse.correct,e,run.correct],
      Nat.add_le_add (Nat.add_le_add_right lim _) (Nat.add_le_add
        (setup_mono (Nat.le_refl _) (Nat.le_refl _) le (Nat.le_refl _) (Nat.le_refl _))
        (Nat.le_trans run.bound (checkCost_mono (Nat.le_refl _) (Nat.le_refl _) le
          (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))))⟩
  | none | some (_, _::_) =>
    ⟨false,parse.ticks+1,by simp [bitCheck,← parse.correct,e],
      Nat.le_trans (Nat.add_le_add_right lim _) (Nat.le_add_right ..)⟩


def guardedCost (q n m d c r K : Nat) :=
  (maxBits q n K r + 1) + 1 + witnessCost q n m d c r K

def guardedRun (arity : ∀ g, rank g ≤ r) (I : Instance rank) (w : Bits) :
    Run (fits (maxBits q I.n (I.cap r) r) w && bitCheck I.u I.P (I.cap r) w)
      (guardedCost q I.n I.m I.P.assumptions.length I.P.goals.length r (I.cap r)) :=
  let guard := fitsRun (maxBits q I.n (I.cap r) r) w
  if e : guard.result then
    let run := witnessRun arity I.u I.P (I.cap r) w ((fits_iff ..).mp (guard.correct ▸ e))
    ⟨run.result,guard.ticks+1+run.ticks,by simp [← guard.correct,e,run.correct],
      Nat.add_le_add (Nat.add_le_add_right guard.bound _) run.bound⟩
  else
    ⟨false,guard.ticks+1,by simp [← guard.correct,e],
      Nat.le_trans (Nat.add_le_add_right guard.bound _) (Nat.le_add_right ..)⟩

def guardedPolynomial (l : Nat) :=
  let guard := bitPolynomial l + 1
  let setup := setupCost l l (certificateBound l l l) l l
  guard + 1 + (Reader.witnessRate * guard + 1 + (setup + workPolynomial l))

theorem guarded_bound (arity : ∀ g, rank g ≤ r) (I : Instance rank) :
    guardedCost q I.n I.m I.P.assumptions.length I.P.goals.length r (I.cap r) ≤
      guardedPolynomial (q + r + ((instanceCodec rank).pack I).length) := by
  let l := q + r + ((instanceCodec rank).pack I).length
  obtain ⟨bits,checks⟩ := budgets arity I
  have len := (instance_bounds rank arity I).1
  unfold Instance.width at len
  have cap : I.cap r ≤ certificateBound l l l :=
    certificateBound_mono (by omega) (by omega) (by omega)
  have setup : setupCost I.n I.m (I.cap r) I.P.assumptions.length I.P.goals.length ≤
      setupCost l l (certificateBound l l l) l l :=
    setup_mono (by omega) (by omega) cap (by omega) (by omega)
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right bits _) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right bits _)) _) (Nat.add_le_add setup checks))

def totalPolynomial (l : Nat) := Reader.sourceRate * (l+1) + 1 + guardedPolynomial l

/-- An executable meter for both parsers, the witness length guard, and
    the complete graph procedure. The bound contains no witness length. -/
def machineRun (arity : ∀ g, rank g ≤ r) (s w : Bits) :
    Run (machine rank r s w) (totalPolynomial (q+r+s.length)) :=
  let parse := Reader.source rank s
  have lim := parse.limit (Nat.le_add_left s.length (q+r))
  match e : parse.parsed with
  | some (I,[]) =>
    let run := guardedRun arity I w
    have eq : s = (instanceCodec rank).pack I := by
      simpa using ((instanceCodec rank).spec ..).mp (parse.correct.symm.trans e)
    ⟨run.result,parse.ticks+1+run.ticks,by
      simp only [machine,Codec.exactly,← parse.correct,e]
      exact run.correct,
      Nat.add_le_add (Nat.add_le_add_right lim _) (Nat.le_trans run.bound
        (eq ▸ guarded_bound arity I))⟩
  | none | some (_, _::_) =>
    ⟨false,parse.ticks+1,by simp [machine,Codec.exactly,← parse.correct,e],
      Nat.le_trans (Nat.add_le_add_right lim _) (Nat.le_add_right ..)⟩

def execute (arity : ∀ g, rank g ≤ r) (s w : Bits) : Bool × Nat :=
  let run := machineRun arity s w
  (run.result,run.ticks)

/-- Uniform bound for the metered implementation and language theorem
    for arbitrary inputs, including malformed streams. -/
theorem polynomial_verifier (A : Alphabet rank) (arity : ∀ g, rank g ≤ r) (s : Bits) :
    let l := q + r + s.length
    (∀ w, (execute arity s w).1 = machine rank r s w ∧
      (execute arity s w).2 ≤ totalPolynomial l) ∧
    (Language rank s ↔ ∃ w : Bits, w.length ≤ bitPolynomial l ∧ (execute arity s w).1) := by
  intro l
  refine ⟨fun w => ⟨(machineRun arity s w).correct,(machineRun arity s w).bound⟩,?_⟩
  have eq (w) : (execute arity s w).1 = machine rank r s w := (machineRun arity s w).correct
  simp only [eq]
  exact language_iff A arity s

end JCA.DAG
