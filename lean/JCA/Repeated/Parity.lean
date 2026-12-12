import JCA.Repeated.Growth

/- A positive and a negative family over exactly the same sample.
   The program decrements the input twice per cycle. If only one
   decrement succeeds it enters an infinite increment loop. -/
namespace JCA.Repeated.Parity
open Binary Branching

inductive State where
  | even
  | odd
  | yes
  | loop
  deriving DecidableEq

def letters : Cover State :=
  ⟨[.even,.odd,.yes,.loop],fun q => by cases q <;> simp⟩

def program : Program State where
  entry := .even
  code
    | .even => .testL .yes .odd
    | .odd => .testL .loop .even
    | .yes => .halt
    | .loop => .incR .loop

theorem infinite (n m : Nat) : ¬ program.Halts ⟨.loop,n,m⟩ := by
  rw [program.halts_iff]
  rintro ⟨k,h⟩
  induction k generalizing m with
  | zero => contradiction
  | succ k ih => exact ih (m+1) h

theorem next {q q' : State} {n m n' m' : Nat}
    (step : program.next ⟨q,n,m⟩ = some ⟨q',n',m'⟩) :
    program.Halts ⟨q,n,m⟩ ↔ program.Halts ⟨q',n',m'⟩ := by
  constructor
  · intro h
    cases h with
    | done h => rw [h] at step; contradiction
    | more h run => rw [step] at h; cases h; exact run
  · exact .more step

theorem cycle (n : Nat) : program.Accepts (n+2) ↔ program.Accepts n :=
  (next (q := .even) (q' := .odd) (n := n+2) (m := 0) (n' := n+1) (m' := 0) rfl).trans
    (next (q' := .even) (n' := n) (m' := 0) rfl)

theorem yes (n : Nat) : program.Accepts (2*n) := by
  induction n with
  | zero =>
    exact .more (w := ⟨.yes,0,0⟩) rfl (.done rfl)
  | succ n ih => rw [Nat.mul_succ,cycle]; exact ih

theorem no (n : Nat) : ¬ program.Accepts (2*n+1) := by
  induction n with
  | zero =>
    intro ok
    have one := (next (q := .even) (q' := .odd) (n := 1) (m := 0) (n' := 0) (m' := 0) rfl).mp ok
    exact infinite 0 0 ((next (q := .odd) (q' := .loop) (n := 0) (m := 0)
      (n' := 0) (m' := 0) rfl).mp one)
  | succ n ih => rw [show 2*(n+1)+1=2*n+1+2 by omega,cycle]; exact ih

variable {S : Type} {r : S → Nat} (P : Padding r)

theorem controls (n : Nat) :
    let T := program.family letters P
    T.Asked (2*n) ∧ ¬ T.Asked (2*n+1) ∧ T.Split (2*n+1) :=
  ⟨(program.reduction letters P _).mpr (yes n),
    fun h => no n ((program.reduction letters P _).mp h),program.split letters P _⟩

end JCA.Repeated.Parity
