import JCA.PairRun.Layout
import JCA.GroupRun.Power

namespace JCA.PairRun
open PairWords
open Words (Signature Letter step next applyWord spell)
open GroupRun (power powerRun power_exact)
open GroupRun.Loop (iterate)

variable {S X : Type} {rank : S → Nat} {n : Nat}

theorem power_spell (a : Letter rank) (k : Nat) (p : Pattern rank X) :
    power a k p = spell (List.replicate k a) p := by
  suffices ∀ j h, iterate (n := k) (fun _ => step a) p j h =
      spell (List.replicate j a) p from this k _
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih => intro h; rw [iterate,ih,List.replicate_succ]; rfl

variable (s : Signature rank) (b : Letter rank)

/-- Ground suffix shared by the fixed labels of one group. -/
def core (i j : Nat) :=
  applyWord (List.replicate j s.g) (next b (applyWord (List.replicate i s.g) (next b s.tip)))

theorem core_step (i j : Nat) : core s b i (j+1) = next s.g (core s b i j) := by
  rw [core,List.replicate_succ]; rfl

theorem tail_eq (i j : Nat) :
    applyWord (tailWord s b i j) s.base = next b (core s b i j) := by
  simp only [tailWord,applyWord,Words.apply_append,core]
  rfl

def coreRun (i j : Nat) : DAG.Run (Pattern.lift (core s b i j) : Pattern rank X)
    (6*i+6*j+20) :=
  let a := powerRun s.g i (Pattern.lift (next b s.tip) : Pattern rank X)
  let t := powerRun s.g j (step b a.result)
  ⟨t.result,a.ticks+t.ticks+18,
    by
      rw [t.correct,a.correct,power_exact]
      exact power_exact s.g j (next b (applyWord (List.replicate i s.g) (next b s.tip))),
    by
      have := a.bound
      have := t.bound
      unfold GroupRun.Loop.budget at *
      omega⟩

def lowRun (i : Fin n) :
    DAG.Run (Pattern.lift (low s b i) : Pattern rank X) (6*n+20) :=
  let a := powerRun s.g i.val (Pattern.lift (next b s.base) : Pattern rank X)
  ⟨step b a.result,a.ticks+12,
    by
      rw [a.correct,power_exact,low,Groups.label]
      simp only [List.replicate_zero,List.nil_append,applyWord,Words.apply_append]
      rfl,
    by have h := a.bound; unfold GroupRun.Loop.budget at h; omega⟩

def fixedRun (i : Fin n) (j : Nat) :
    DAG.Run (Pattern.lift (fixed s b i j) : Pattern rank X) (6*n+6*j+32) :=
  let r := coreRun (X := X) s b (i.val+1) j
  ⟨step s.g (step b r.result),r.ticks+12,
    by rw [r.correct,fixed,tail_eq]; rfl,
    by have := r.bound; omega⟩

def specialRun (j : Nat) :
    DAG.Run (Pattern.lift (special s b j) : Pattern rank X) (6*j+32) :=
  let r := coreRun (X := X) s b 0 j
  ⟨step s.g (step s.g (step b r.result)),r.ticks+12,
    by rw [r.correct,special,tail_eq]; rfl,
    by have := r.bound; omega⟩

end JCA.PairRun
