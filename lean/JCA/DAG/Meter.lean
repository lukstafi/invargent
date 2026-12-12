import Std

namespace JCA.DAG

/-- The meter counts primitive tests, branches and list visits. Every
    run produces both an answer and a count. Its type records agreement
    with a reference expression and a proved upper bound. -/
structure Work {α : Type} (answer : Unit → α) (budget : Nat) where
  result : α
  ticks : Nat
  correct : result = answer ()
  bound : ticks ≤ budget

/-- Delay reference expressions so composing runs can use their
    computed results without also evaluating the specifications. -/
abbrev Run {α : Type} (answer : α) (budget : Nat) := Work (fun _ => answer) budget

def scanCost (size body : Nat) := size * (body + 1) + 1

theorem scan_mono {s t a b : Nat} (h : s ≤ t) (e : a ≤ b) :
    scanCost s a ≤ scanCost t b :=
  Nat.add_le_add_right (Nat.mul_le_mul h (Nat.add_le_add_right e _)) _

@[simp] theorem scan_succ (n d : Nat) :
    scanCost (n+1) d = d + scanCost n d + 1 := by
  simp only [scanCost,Nat.succ_mul]
  omega

namespace Work
variable {α β γ : Type} {a : Unit → α} {b : Unit → β} {m n : Nat}

@[inline] def weaken (r : Work a m) (h : m ≤ n) : Work a n :=
  ⟨r.result,r.ticks,r.correct,Nat.le_trans r.bound h⟩

@[inline] def change (r : Work a m) {x : α} (h : a () = x) : Run x m :=
  ⟨r.result,r.ticks,r.correct.trans h,r.bound⟩

@[inline] def bind (r : Work a m) (k : α → β) (f : ∀ x, x = a () → Run (k x) n) :
    Run (k (a ())) (m+n) :=
  let t := f r.result r.correct
  ⟨t.result,r.ticks + t.ticks,t.correct.trans (congrArg k r.correct),
    Nat.add_le_add r.bound t.bound⟩

@[inline] def both (r : Work a m) (s : Work b n) (f : α → β → γ) : Run (f (a ()) (b ())) (m+n+1) :=
  ⟨f r.result s.result,r.ticks + s.ticks + 1,by rw [r.correct,s.correct],
    Nat.add_le_add_right (Nat.add_le_add r.bound s.bound) _⟩

@[inline] def conj {x y : Unit → Bool} (r : Work x m) (s : Work y n) :=
  r.both s (· && ·)
@[inline] def disj {x y : Unit → Bool} (r : Work x m) (s : Work y n) :=
  r.both s (· || ·)

/-- Branch without forcing the unused continuation. -/
@[inline] def branch {p : Prop} [Decidable p] (r : Run (decide p) m)
    {x y : Unit → α} (yes : Unit → Work x n) (no : Unit → Work y n) :
    Run (if p then x () else y ()) (m+1+n) :=
  if h : r.result then
    let t := yes ()
    ⟨t.result,r.ticks+1+t.ticks,by
      rw [r.correct] at h
      rw [if_pos (of_decide_eq_true h)]
      exact t.correct, Nat.add_le_add (Nat.add_le_add_right r.bound _) t.bound⟩
  else
    let t := no ()
    ⟨t.result,r.ticks+1+t.ticks,by
      rw [r.correct,decide_eq_true_eq] at h
      rw [if_neg h]
      exact t.correct,Nat.add_le_add (Nat.add_le_add_right r.bound _) t.bound⟩

end Work

namespace Run
variable {α : Type} {d : Nat}

def unit (a : α) : Run a 1 := ⟨a,1,rfl,Nat.le_refl _⟩

variable {p : α → Bool} (test : ∀ a, Run (p a) d)

/-- Eager scans charge for every suffix, even when a Boolean operator
    could short-circuit. Only the metered test reaches the recursion.
    Neither its specification nor the bound on its cost is an input. -/
@[nospecialize] private def scan {β : Type} (test : α → Bool × Nat)
    (start : β) (combine : α → Bool → β → β) : List α → β × Nat
  | [] => (start, 1)
  | a :: xs =>
    let first := test a
    let rest := scan test start combine xs
    (combine a first.1 rest.1, first.2 + rest.2 + 1)

section
variable {β : Type} (start : β) (combine : α → Bool → β → β)
    (ref : List α → β) (nil : ref [] = start)
    (cons : ∀ a xs, ref (a :: xs) = combine a (p a) (ref xs))

include nil cons in
private theorem scan_ok (xs : List α) :
    let r := scan (fun x => let b := test x; (b.result, b.ticks)) start combine xs
    r.1 = ref xs ∧ r.2 ≤ scanCost xs.length d := by
  induction xs with
  | nil => exact ⟨nil.symm, by simp [scan, scanCost]⟩
  | cons a xs ih =>
    simp only [scan, cons, List.length_cons, scan_succ]
    exact ⟨by rw [(test a).correct, ih.1], Nat.succ_le_succ (Nat.add_le_add (test a).bound ih.2)⟩

@[inline] private def collect (nil : ref [] = start)
    (cons : ∀ a xs, ref (a :: xs) = combine a (p a) (ref xs))
    (xs : List α) : Run (ref xs) (scanCost xs.length d) :=
  let r := scan (fun x => let b := test x; (b.result, b.ticks)) start combine xs
  have ok := scan_ok test start combine ref nil cons xs
  ⟨r.1, r.2, ok.1, ok.2⟩

end

@[inline] def any (xs : List α) : Run (xs.any p) (scanCost xs.length d) :=
  collect test false (fun _ b t => b || t) (fun ys => ys.any p) rfl
    (fun _ _ => List.any_cons) xs

@[inline] def all (xs : List α) : Run (xs.all p) (scanCost xs.length d) :=
  collect test true (fun _ b t => b && t) (fun ys => ys.all p) rfl
    (fun _ _ => List.all_cons) xs

@[inline] def filter (xs : List α) : Run (xs.filter p) (scanCost xs.length d) :=
  collect test [] (fun a b t => if b then a::t else t) (List.filter p) rfl
    (fun _ _ => List.filter_cons) xs

end Run
end JCA.DAG
