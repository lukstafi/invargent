import InvarGenT.Native.DotprodMachine

namespace InvarGenT.Native.Dotprod.Machine
open Arrays Controls Runtime

/-- At entry to the ith iteration, the argument expression evaluates
    to i. On the first iteration it is 0. Subsequently it is j+1 in
    the preceding frame. -/
def At (w n m : Nat) (σ : Scheme) (i : Nat) :=
  ∃ ρ a, Visits w n m (program σ) ρ (.app (.var 5) a) ∧
    ρ 5 = .fn ∧ Executes w n m ρ a (.num i)

variable {w n m i : Nat} {σ : Scheme}

theorem initial (rep : Fits w n) : At w n m σ 0 := by
  have len := array_length (m := m) rep
  have zero : Fits w 0 := exact_nat rep (Nat.zero_le n)
  refine ⟨saved n,.lit 0,?_,rfl,.lit (stored zero)⟩
  have atLet : Visits w n m (program σ) (outer n) (.letRec 5 σ loop first) :=
    .next .here (.opening len (.bind 6 (Addr.num n)))
  exact .next atLet (.recBody (v := Addr.fn) (.closure rfl))

theorem At.enter {j : Fin 2} (here : At w n m σ i) (ok : Guard w n m i j) :
    Visits w n m (program σ) (frame n i) (body j) := by
  obtain ⟨ρ,a,path,fn,arg⟩ := here
  exact .next path (.arm (p := pat) (m := count) (l := left) (r := right) (e := body)
    (saved := saved n) j (.var 5) arg (by rw [fn]; rfl) (.bind 0 (Addr.num i))
    (.inr ⟨rfl,fun _ => ok⟩))

theorem At.first_read (here : At w n m σ i) (rep : Fits w n) (h : i < n) :
    Visits w n m (program σ) (frame n i) (read 2) :=
  .next (here.enter (continue_guard rep h)) (.direct .rhs)

theorem At.after_left (here : At w n m σ i) (rep : Fits w n) (h : i < n) :
    Visits w n m (program σ) (frame n i) second :=
  .next (here.enter (continue_guard rep h)) (.opening (left_read rep h) (.wild _))

theorem At.second_read (here : At w n m σ i) (rep : Fits w n) (h : i < n) :
    Visits w n m (program σ) (frame n i) (read 3) :=
  .next (here.after_left rep h) (.direct .rhs)

theorem At.succ (here : At w n m σ i) (rep : Fits w n) (h : i < n) (r : i < m) :
    At w n m σ (i+1) := by
  have reach : Visits w n m (program σ) (frame n i) next :=
    .next (here.after_left rep h) (.opening (right_read rep h r) (.wild _))
  exact ⟨_,_,reach,rfl,increment rep h⟩

theorem iterations (rep : Fits w n) (l : i ≤ n) (r : i ≤ m) : At w n m σ i := by
  induction i with
  | zero => exact initial rep
  | succ i ih => exact (ih (by omega) (by omega)).succ rep (by omega) (by omega)

theorem reaches_both (rep : Fits w n) (l : i < n) (r : i ≤ m) :
    Visits w n m (program σ) (frame n i) (read 2) ∧
    Visits w n m (program σ) (frame n i) (read 3) := by
  have here := iterations (σ := σ) rep (Nat.le_of_lt l) r
  exact ⟨here.first_read rep l,here.second_read rep l⟩

/-- A short right array is exposed by the first missing slot. All
    preceding reads, including the left read at that slot, can return. -/
theorem short (rep : Fits w n) (h : m < n) (σ : Scheme) :
    Visits w n m (program σ) (frame n m) (read 3) ∧ Fails w n m (frame n m) (read 3) := by
  refine ⟨(reaches_both rep h (Nat.le_refl m)).2, ?_⟩
  have left : Executes w n m (frame n m) (.app (.var 4) (.var 3)) (.prim 3) :=
    .call (x := 1) (.var 4) (.var 3) rfl (Table.Call.get (a := 1) rfl rfl)
  exact Table.out_of_bounds (a := 1) left (.var 0) rfl
    (stored (exact_nat rep (Nat.le_of_lt h)))
    (by change ¬ InBounds m m; unfold InBounds; omega)

def Safe (w n m : Nat) (σ : Scheme) :=
  ∀ ρ e, Visits w n m (program σ) ρ e →
    ¬ Fails w n m ρ e ∧ ¬ Overflow ⟨w,true⟩ (heap w n m) (calls w n m) ρ e

theorem safe_iff (rep : Fits w n) : Safe w n m (progress n) ↔ n ≤ m := by
  constructor
  · intro ok
    apply Nat.le_of_not_gt
    intro bad
    obtain ⟨path,fail⟩ := short rep bad (progress n)
    exact (ok _ _ path).1 fail
  · intro order _ _ path
    exact safe rep order (supplied w n m) (contents w n m) path

end InvarGenT.Native.Dotprod.Machine
