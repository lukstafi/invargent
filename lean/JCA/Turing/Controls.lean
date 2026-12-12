import JCA.Turing.Simulation

namespace JCA.Turing.Controls
open Diagonal Stacks

/-- Start by overwriting the scanned cell with a work symbol. Visit
    the blank just to the left and write a two there. Return, verify
    the work symbol, write a one, and check both writes. A failed test
    loops forever. Only the expected value in the last test varies. -/
def bounce (expected : A 1) : Program where
  states := 5
  extra := 1
  initial := 0
  next q a := match q.val with
    | 0 => some (1,3,.left)
    | 1 => if a = 0 then some (2,2,.right) else some (5,a,.stay)
    | 2 => if a = 3 then some (3,1,.left) else some (5,a,.stay)
    | 3 => if a = 2 then some (4,2,.right) else some (5,a,.stay)
    | 4 => if a = expected then none else some (5,a,.stay)
    | _ => some (5,a,.stay)

theorem positive (w : List (A 1)) :
    (bounce 1).machine.haltsBy w 3 = false ∧ (bounce 1).machine.haltsBy w 4 = true := by
  cases w <;> exact ⟨rfl,rfl⟩

private theorem loop (n : Nat) (l : List (A 1)) (a : A 1) (r : List (A 1)) :
    Window.within (bounce 2).machine n ⟨5,l,a::r⟩ = false := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem negative (w : List (A 1)) (n : Nat) :
    (bounce 2).machine.haltsBy w n = false := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => cases w <;> rfl
  | n+5 => exact loop n [2] 1 w.tail

theorem one : (bounce 1).Self :=
  (Machine.halts_iff _ _).mpr ⟨4,(positive _).2⟩

theorem two : ¬ (bounce 2).Self := by
  intro h
  obtain ⟨n,t⟩ := (Machine.halts_iff _ _).mp h
  rw [negative] at t
  contradiction

def reaches (p : Program) (w : List Bool) :=
  Stacks.Run (compile p.machine p.statesCover p.alphabet) (start p.machine (p.word w)) goal

theorem accepted (w : List Bool) : reaches (bounce 1) w :=
  (reduction _ _ _ _).mpr ((Machine.halts_iff _ _).mpr ⟨4,(positive _).2⟩)

theorem rejected (w : List Bool) : ¬ reaches (bounce 2) w := by
  intro h
  obtain ⟨n,t⟩ := (Machine.halts_iff _ _).mp ((reduction _ _ _ _).mp h)
  rw [negative] at t
  contradiction

/-- The one-state, three-symbol table has three missing instructions.
    Its three header fields and three entries are all zero. -/
def tiny : Program := ⟨0,0,0,fun _ _ => none⟩

example : tiny.encode = [false,false,false,false,false,false] := by rfl
example : check tiny.encode 0 = true := by rfl
example : check (tiny.encode ++ [true]) 0 = false := by rfl
example : check (false::tiny.encode) 0 = false := by rfl

end JCA.Turing.Controls
