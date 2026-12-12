import JCA.Unary.Numbering

namespace JCA.Unary.CNF
open Std Words.ThreeSAT
variable {V : Type} [DecidableEq V] [Hashable V]

/-- Insert from right to left so the first occurrence wins.
    A reversed list and a left fold keep the recursion tail-recursive. -/
def fill (n : Nat) (xs : List V) : HashMap V Nat × Nat :=
  xs.reverse.foldl (fun (m,k) x => (m.insert x (k-1),k-1)) (∅,n + xs.length)

theorem fill_cons (n : Nat) (x : V) (xs : List V) :
    fill n (x :: xs) =
      ((fill (n+1) xs).1.insert x ((fill (n+1) xs).2 - 1),(fill (n+1) xs).2 - 1) := by
  rw [fill,List.reverse_cons,List.foldl_append,List.length_cons,
    show n + (xs.length + 1) = n+1 + xs.length by omega]
  rfl

theorem remaining (n : Nat) (xs : List V) : (fill n xs).2 = n := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih => rw [fill_cons]; exact congrArg (· - 1) (ih (n+1))

theorem table_get (n : Nat) (xs : List V) (x : V) :
    (fill n xs).1.getD x (n + xs.length) = n + xs.idxOf x := by
  induction xs generalizing n with
  | nil => simp [fill]
  | cons y ys ih =>
    rw [fill_cons,remaining,List.length_cons,List.idxOf_cons,
      show n + (ys.length + 1) = n + 1 + ys.length by omega]
    dsimp only
    rw [HashMap.getD_insert,ih]
    cases y == x <;> simp <;> omega

def fastNumbered (cs : Formula V) : Formula Nat :=
  let xs := names cs
  let m := (fill 0 xs).1
  let fallback := xs.length
  cs.map (rename (fun x => m.getD x fallback))

theorem fast_eq (cs : Formula V) : fastNumbered cs = numbered cs := by
  have lookup : (fun x => (fill 0 (names cs)).1.getD x (names cs).length) = (names cs).idxOf := by
    funext x
    simpa only [Nat.zero_add] using table_get 0 (names cs) x
  exact congrArg (fun f => cs.map (rename f)) lookup

end JCA.Unary.CNF
