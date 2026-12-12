import JCA.Turing.Time

namespace JCA.Turing.Sharp
open Stacks

/-- Staying still incurs the smallest cost. Moving left extends the
    represented interval on every step and incurs the largest. -/
def rate (left : Bool) := if left then 5 else 2

def countdown (left : Bool) (n : Nat) : Machine (Fin (n+1)) Unit where
  initial := Fin.last n
  blank := ()
  next i _ :=
    if i.val = 0 then none
    else some (⟨i.val-1,by omega⟩,(),if left then .left else .stay)

theorem exact_cost (b : Bool) (n : Nat) (i : Fin (n+1)) (r : List Unit) :
    Count (countdown b n) ⟨i,[],r⟩ i.val (rate b * i.val + cleanup ⟨i,[],r⟩) := by
  obtain ⟨k,h⟩ := i
  induction k generalizing r with
  | zero =>
    rw [show (⟨0,h⟩ : Fin (n+1)).val = 0 from rfl,Nat.mul_zero,Nat.zero_add]
    exact .halt rfl
  | succ k ih =>
    let i : Fin (n+1) := ⟨k,by omega⟩
    have yes : Window.read (countdown b n) ⟨⟨k+1,h⟩,[],r⟩ =
        some (i,(),if b then .left else .stay) := rfl
    cases b
    · have c := Count.step yes (ih (()::r.tail) (by omega))
      simp only [Dir.cost,rate,Bool.false_eq_true,if_false,cleanup,List.tail_cons,Fin.val_mk] at c ⊢
      exact (show 2 + (2*k + (r.tail.length + 2 + 0 + 1)) =
        2*(k+1) + (r.tail.length + 2 + 0 + 1) by omega) ▸ c
    · have c := Count.step yes (ih (()::()::r.tail) (by omega))
      simp only [Dir.cost,rate,if_true,cleanup,List.tail_cons,List.length_cons,Fin.val_mk] at c ⊢
      exact (show 4 + (5*k + (r.tail.length + 1 + 2 + 0 + 1)) =
        5*(k+1) + (r.tail.length + 2 + 0 + 1) by omega) ▸ c

def states (n : Nat) : Binary.Cover (Fin (n+1)) :=
  ⟨List.finRange _,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def alphabet : Binary.Cover Unit := ⟨[()],fun _ => .head _⟩

theorem attained (left : Bool) (n : Nat) (w : List Unit) :
    let M := countdown left n
    M.Stops (M.input w) n ∧
      Path (Step (compile M (states n) alphabet)) (rate left*n + max 1 w.length + 2)
        (start M w) goal := by
  let M := countdown left n
  have c : Count M (Window.initial M w) n (rate left*n + cleanup (Window.initial M w)) :=
    exact_cost left n (Fin.last n) w
  rw [cleanup_input,← Nat.add_assoc] at c
  exact ⟨(stops_iff M (Window.matches_input M w) _).mpr ⟨_,c⟩,count_path _ _ _ c⟩

end JCA.Turing.Sharp
