import JCA.Turing.Reduction

namespace JCA.Turing
open Stacks

variable {Q A : Type} (M : Machine Q A)

/-- Count actual machine instructions before the first missing one. -/
inductive Machine.Stops : Point Q A → Nat → Prop
  | halt {x} : M.next x.state (x.tape x.head) = none → Stops x 0
  | step {x q a d n} : M.next x.state (x.tape x.head) = some (q,a,d) →
      Stops (x.move q a d) n → Stops x (n+1)

theorem Machine.unique {x : Point Q A} {m n}
    (h : M.Stops x m) (g : M.Stops x n) : m = n := by
  induction h generalizing n with
  | halt no =>
    cases g with
    | halt => rfl
    | step yes => cases no.symm.trans yes
  | step yes _ ih =>
    cases g with
    | halt no => cases no.symm.trans yes
    | step yes' rest =>
      cases yes.symm.trans yes'
      exact congrArg Nat.succ (ih rest)

theorem stops_iff {x : Window Q A} {p : Point Q A} (h : x.Matches M.blank p) (n : Nat) :
    M.Stops p n ↔ ∃ k, Count M x n k := by
  constructor
  · intro t
    induction t generalizing x with
    | halt no => exact ⟨_,.halt ((Window.read_eq M h).trans no)⟩
    | @step p q a d n yes _ ih =>
      obtain ⟨k,u⟩ := ih (h.move q a d)
      exact ⟨_,.step ((Window.read_eq M h).trans yes) u⟩
  · rintro ⟨k,c⟩
    induction c generalizing p with
    | halt no => exact .halt ((Window.read_eq M h).symm.trans no)
    | step yes _ ih => exact .step ((Window.read_eq M h).symm.trans yes) (ih (h.move _ _ _))

/-- The number of represented cells, including the scanned cell even
    if the right stack is empty, is cleanup minus two. A move retains
    this interval or extends it by one. -/
theorem window_bound (x : Window Q A) (b : A) (q : Q) (a : A) (d : Dir) :
    cleanup x ≤ cleanup (x.move b q a d) ∧ cleanup (x.move b q a d) ≤ cleanup x + 1 := by
  cases d <;> simp [cleanup,Window.move] <;> omega

theorem count_bounds {x : Window Q A} {n k} (h : Count M x n k) :
    2*n + cleanup x ≤ k ∧ k ≤ 5*n + cleanup x := by
  induction h with
  | halt => simp
  | @step x q a d n k yes _ ih =>
    have := window_bound x M.blank q a d
    have := d.cost_range
    omega

theorem cleanup_input (w : List A) :
    cleanup (Window.initial M w) = max 1 w.length + 2 := by
  simp [cleanup, Window.initial]
  omega

variable (qs : Binary.Cover Q) (alphabet : Binary.Cover A)

/-- Every path to the goal has the same length. Its cost includes
    both empty tests, all pops during cleanup, and the last scan. -/
theorem duration (w : List A) {n k} (t : M.Stops (M.input w) n)
    (p : Path (Step (compile M qs alphabet)) k (start M w) goal) :
    2*n + max 1 w.length + 2 ≤ k ∧ k ≤ 5*n + max 1 w.length + 2 := by
  obtain ⟨m,h⟩ := path_count M qs alphabet (x := Window.initial M w) p
  obtain rfl := M.unique t ((stops_iff M (Window.matches_input M w) m).mpr ⟨k,h⟩)
  have := count_bounds M h
  rw [cleanup_input] at this
  omega

theorem timed (w : List A) {n} (t : M.Stops (M.input w) n) :
    ∃ k, Path (Step (compile M qs alphabet)) k (start M w) goal ∧
      2*n + max 1 w.length + 2 ≤ k ∧ k ≤ 5*n + max 1 w.length + 2 := by
  obtain ⟨k,h⟩ := (stops_iff M (Window.matches_input M w) n).mp t
  have p := count_path M qs alphabet h
  exact ⟨k,p,duration M qs alphabet w t p⟩

theorem path_unique (x : Config (State Q A) A) {j k}
    (p : Path (Step (compile M qs alphabet)) j x goal)
    (r : Path (Step (compile M qs alphabet)) k x goal) : j = k := by
  obtain ⟨m,e,t⟩ := suffix M qs alphabet p r
  cases t with
  | refl => exact e.symm
  | cons h => exact (terminal _ _ _ _ h).elim

end JCA.Turing
