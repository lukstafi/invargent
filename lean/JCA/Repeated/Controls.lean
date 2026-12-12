import JCA.Repeated.Diagonal

namespace JCA.Repeated.Universal
open Interpreter CM2 Branching LinearExamples

/-- The three-instruction example in Dudenhefner, FSCD 2022, Example 3.
    The first decrement jumps out of range on success. With an empty
    counter the next two instructions undo one another and loop. -/
def cycle : Code := [.decL 4,.incL,.decL 0]

#guard iter 64 (input cycle ⟨0,1,0⟩) == E.stop
#guard iter 128 (input cycle ⟨0,0,0⟩) != E.stop
#guard iter 96 (input [.incR,.decR 3] ⟨0,0,0⟩) == E.stop

theorem exits (n m : Nat) : Terminates cycle ⟨0,n+1,m⟩ :=
  ⟨⟨4,n,m⟩,.more (.decL rfl) (.same _),rfl⟩

def trapped (x : Point) : Prop :=
  (x.state = 0 ∧ x.left = 0) ∨ (x.state = 1 ∧ x.left = 0) ∨ (x.state = 2 ∧ x.left = 1)

theorem no_exit (m : Nat) : ¬ Terminates cycle ⟨0,0,m⟩ := by
  have stays {v w : Point} (step : Step cycle v w) (h : trapped v) : trapped w := by
    cases step <;> rename_i read <;>
      rcases h with (⟨p,n⟩|⟨p,n⟩|⟨p,n⟩) <;> cases p <;> simp [cycle] at read <;>
      simp_all [trapped]
  rintro ⟨y,path,out⟩
  have keep {v w : Point} (p : Path cycle v w) : trapped v → trapped w := by
    induction p with
    | same => exact id
    | more s _ ih => exact fun h => ih (stays s h)
  have h := keep path (.inl ⟨rfl,rfl⟩)
  rcases h with (⟨p,_⟩|⟨p,_⟩|⟨p,_⟩) <;> rw [p] at out <;> contradiction

theorem cycle_iff (n m : Nat) : accepts (cycle,⟨0,n,m⟩) ↔ 0 < n := by
  cases n with
  | zero => exact ⟨fun h => (no_exit m h).elim,fun h => (Nat.lt_irrefl _ h).elim⟩
  | succ n => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ => exits n m⟩

theorem test {S : Type} {r : S → Nat} (F : Indexed Instance r) (ok : F.Correct accepts)
    (n m : Nat) :
    (F.family.Asked (cycle,⟨0,n,m⟩) ↔ 0 < n) ∧ F.family.Split (cycle,⟨0,0,m⟩) :=
  ⟨(ok _).1.trans (cycle_iff n m),(ok _).2.2.1⟩

end JCA.Repeated.Universal
