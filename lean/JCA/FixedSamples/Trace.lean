import JCA.FixedSamples.Space

namespace JCA.FixedSamples
open DAG

abbrev Trace (A V : Type) := List (A × V)

variable {A V : Type} (vs : Space V) (fallback : V)
    (ask : Trace A V → Bool)

def pick (x : A) (r : Trace A V) :=
  ((vs.list.find? fun v => ask ((x,v)::r)).getD fallback)

/-- Re-run the decision procedure with one new commitment per point.
    A feasible initial trace always has a successful next choice. -/
def fill : List A → Trace A V → Trace A V
  | [], r => r
  | x :: xs, r => fill xs ((x,pick vs fallback ask x r) :: r)

def Fits (f : A → V) (r : Trace A V) := ∀ e ∈ r, f e.1 = e.2

def Decides (ask : Trace A V → Bool) (good : (A → V) → Prop) :=
  ∀ r, ask r ↔ ∃ f, good f ∧ Fits f r

variable {good : (A → V) → Prop} (correct : Decides ask good)

include correct in
theorem pick_ok (x : A) {r} (yes : ask r) :
    ask ((x,pick vs fallback ask x r)::r) := by
  obtain ⟨f,ok,hit⟩ := (correct _).mp yes
  have test : ask ((x,f x)::r) := by
    apply (correct _).mpr
    refine ⟨f,ok,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl|h
    · rfl
    · exact hit _ h
  unfold pick
  cases found : vs.list.find? (fun v => ask ((x,v)::r)) with
  | none => exact (List.find?_eq_none.mp found _ (vs.complete _) test).elim
  | some v =>
    have ok := List.find?_some found
    exact ok

include correct in
theorem fill_ok (xs : List A) {r} (yes : ask r) : ask (fill vs fallback ask xs r) := by
  induction xs generalizing r with
  | nil => exact yes
  | cons x xs ih => exact ih (pick_ok vs fallback ask correct x yes)

theorem fill_length (xs : List A) (r : Trace A V) :
    (fill vs fallback ask xs r).length = xs.length + r.length := by
  induction xs generalizing r with
  | nil => simp [fill]
  | cons x xs ih => rw [fill,ih,List.length_cons,List.length_cons]; omega

theorem fill_mem (xs : List A) (r : Trace A V) (a : A)
    (seen : a ∈ xs ∨ ∃ v, (a,v) ∈ r) : ∃ v, (a,v) ∈ fill vs fallback ask xs r := by
  induction xs generalizing r with
  | nil => exact seen.resolve_left (List.not_mem_nil)
  | cons x xs ih =>
    rw [fill]
    apply ih
    rcases seen with h|⟨v,hv⟩
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inr ⟨_,.head _⟩
      · exact .inl h
    · exact .inr ⟨_,.tail _ hv⟩

variable [DecidableEq A]

def lookup (r : Trace A V) (x : A) : V :=
  ((r.find? fun p => decide (x = p.1)).getD (x,fallback)).2

theorem lookup_eq {r : Trace A V} {f : A → V} (h : Fits f r)
    {x} (mem : ∃ v, (x,v) ∈ r) : lookup fallback r x = f x := by
  obtain ⟨v,here⟩ := mem
  unfold lookup
  cases found : r.find? (fun p => decide (x = p.1)) with
  | none => exact (List.find?_eq_none.mp found _ here (decide_eq_true rfl)).elim
  | some p =>
    have pass := List.find?_some found
    have eq : x = p.1 := of_decide_eq_true pass
    exact ((h _ (List.mem_of_find?_eq_some found)).symm.trans (congrArg f eq.symm))

include correct in
theorem recover {xs : List A} (cover : ∀ a, a ∈ xs) (yes : ask []) :
    good (lookup fallback (fill vs fallback ask xs [])) := by
  obtain ⟨f,ok,hit⟩ := (correct _).mp (fill_ok vs fallback ask correct xs yes)
  have eq : lookup fallback (fill vs fallback ask xs []) = f := funext fun a =>
    lookup_eq fallback hit (fill_mem vs fallback ask xs [] a (.inl (cover a)))
  exact eq.symm ▸ ok

end JCA.FixedSamples
