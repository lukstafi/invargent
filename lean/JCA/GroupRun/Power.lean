import JCA.GroupRun.Layout
import JCA.GroupRun.Loop

namespace JCA.GroupRun
open Groups
open Words (Letter Signature step next applyWord)

variable {S X : Type} {rank : S → Nat} {n : Nat}

abbrev Body (rank : S → Nat) (n : Nat) := Pattern rank (Fin (count n))
abbrev Page (rank : S → Nat) (n : Nat) := Constraint rank (Fin (count n))

/-- Prepend k copies of a letter to an already computed ground term. -/
def power (a : Letter rank) (k : Nat) (t : Pattern rank X) :=
  Loop.iterate (n := k) (fun _ => step a) t k (Nat.le_refl _)

theorem power_exact (a : Letter rank) (k : Nat) (t : Tree rank) :
    power a k (Pattern.lift t : Pattern rank X) =
      Pattern.lift (applyWord (List.replicate k a) t) := by
  suffices ∀ j h, Loop.iterate (n := k) (fun _ => step a) (Pattern.lift t : Pattern rank X) j h =
      Pattern.lift (applyWord (List.replicate j a) t) from this k _
  intro j
  induction j with
  | zero => intro; rfl
  | succ j ih =>
    intro h
    rw [Loop.iterate,ih,List.replicate_succ]
    rfl

def powerRun (a : Letter rank) (k : Nat) (t : Pattern rank X) :
    DAG.Run (power a k t) (Loop.budget k 2) :=
  Loop.run (fun _ => step a) t (fun _ u => ⟨step a u,2,rfl,Nat.le_refl _⟩)

variable (s : Signature rank) (b : Letter rank)

def start (i : Fin n) : Body rank n :=
  step b (power s.g i.val (step b (Pattern.lift s.base)))

theorem start_eq (i : Fin n) :
    start s b i = Pattern.lift (applyWord (label s b i 0) s.base) := by
  have eq : (step b (Pattern.lift s.base) : Body rank n) = Pattern.lift (next b s.base) := rfl
  rw [start,eq,power_exact,label]
  simp only [List.replicate_zero,List.nil_append,applyWord,Words.apply_append]
  rfl

def startRun (i : Fin n) : DAG.Run (start s b i) (Loop.budget n 2 + 12) :=
  (LowerRun.Meter.step (powerRun s.g i.val (step b (Pattern.lift s.base))) (step b) 12).weaken
    (Nat.add_le_add_right (Loop.mono (Nat.le_of_lt i.isLt) (Nat.le_refl _)) _)

def signalRun (i : Fin n) :
    DAG.Run (Pattern.lift (signal s i) : Body rank n) (Loop.budget n 2 + 6) :=
  let r := powerRun s.g (i.val+1) (Pattern.lift s.base : Body rank n)
  (LowerRun.Meter.step r id 6).change (power_exact ..)
    |>.weaken (Nat.add_le_add_right (Loop.mono i.isLt (Nat.le_refl _)) _)

end JCA.GroupRun
