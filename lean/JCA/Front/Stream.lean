import JCA.DAG.Meter

namespace JCA.Front
open DAG
variable {A B X : Type} {n m : Nat}

/-- Emit a list directly onto an existing tail. Concatenation only
    composes emitters. The meter charges the visits in each loop. -/
abbrev Delayed (xs : Unit → List A) (n : Unit → Nat) := ∀ tail, Run (xs () ++ tail) (n ())

/-- Suspend both the reference list and its budget. An emitter may be
    partially applied, so neither index may require a strict traversal. -/
abbrev Stream (xs : List A) (n : Nat) := Delayed (fun _ => xs) (fun _ => n)

namespace Stream

section
variable {x y : Unit → List A} {d e : Unit → Nat}

@[inline] def weaken (s : Delayed x d) (h : d () ≤ e ()) : Delayed x e :=
  fun t => (s t).weaken h

@[inline] def finish (s : Delayed x d) : Run (x ()) (d ()) :=
  (s []).change (List.append_nil _)

@[inline] def append (l : Delayed x d) (r : Delayed y e) : Stream (x () ++ y ()) (e () + d ()) :=
  fun tail =>
    let right := r tail
    let left := l right.result
    ⟨left.result,right.ticks + left.ticks,by rw [left.correct,right.correct,List.append_assoc],
      Nat.add_le_add right.bound left.bound⟩

@[inline] def visit (s : Delayed x d) : Stream (x ()) (d ()+1) := fun t =>
  let r := s t
  ⟨r.result,r.ticks+1,r.correct,Nat.succ_le_succ r.bound⟩

end

def nil : Stream ([] : List A) 1 := fun t => Run.unit t
def one (x : A) : Stream [x] 1 := fun t => Run.unit (x :: t)

/-- Keep the scan independent of both the reference computation and
    the bound on its body. Even an unused higher-order argument can
    cause a compiler to evaluate a closed subexpression eagerly.
    The worker stays fixed across recursive calls. Only the proof
    that the next argument belongs to its domain changes. -/
@[nospecialize] private def scan {domain : List A}
    (w : ∀ x ∈ domain, List B → List B × Nat) :
    (xs : List A) → xs ⊆ domain → List B → List B × Nat
  | [], _, t => (t, 1)
  | x::xs, h, t =>
    let right := scan w xs (fun _ m => h (.tail _ m)) t
    let left := w x (h (.head _)) right.1
    (left.1, right.2 + left.2 + 1)

private theorem scan_ok (f : A → List B) {domain : List A}
    (w : ∀ x ∈ domain, Stream (f x) n) (xs : List A) (h : xs ⊆ domain) (tail : List B) :
    let r := scan (fun x m t => let b := w x m t; (b.result, b.ticks)) xs h tail
    r.1 = xs.flatMap f ++ tail ∧ r.2 ≤ scanCost xs.length n := by
  induction xs with
  | nil => simp [scan, scanCost]
  | cons x xs ih =>
    have sub : xs ⊆ domain := fun _ m => h (.tail _ m)
    let right := scan (fun y m t => let b := w y m t; (b.result, b.ticks)) xs sub tail
    have rest : right.1 = xs.flatMap f ++ tail ∧ right.2 ≤ scanCost xs.length n := ih sub
    let left := w x (h (.head _)) right.1
    change left.result = _ ∧ right.2 + left.ticks + 1 ≤ _
    constructor
    · rw [left.correct, rest.1, List.flatMap_cons, List.append_assoc]
    · rw [List.length_cons, scan_succ, Nat.add_comm n]
      exact Nat.succ_le_succ (Nat.add_le_add rest.2 left.bound)

@[inline] def collect (f : A → List B) (xs : List A) (w : ∀ x ∈ xs, Stream (f x) n) :
    Stream (xs.flatMap f) (scanCost xs.length n) :=
  fun tail =>
    let r := scan (fun x m t => let b := w x m t; (b.result, b.ticks)) xs (List.Subset.refl _) tail
    have ok := scan_ok f w xs (List.Subset.refl _) tail
    ⟨r.1, r.2, ok.1, ok.2⟩

@[inline] def loop (f : A → List B) (s : List A) (le : s.length ≤ m)
    (w : ∀ x ∈ s, Stream (f x) n) : Stream (s.flatMap f) (scanCost m n) :=
  weaken (collect f s w) (scan_mono le (Nat.le_refl _))

@[inline] def use {a : Unit → X} (r : Work a m) (f : X → List A)
    (g : ∀ b, b = a () → Stream (f b) n) : Stream (f (a ())) (m+n) :=
  fun tail => r.bind (fun b => f b ++ tail) (fun b h => g b h tail)

def map (f : A → B) : (xs : List A) → Stream (xs.map f) (scanCost xs.length 1)
  | [] => nil
  | x :: xs => weaken (visit (append (one (f x)) (map f xs))) (by
      rw [List.length_cons,scan_succ]; omega)

end Stream

def sizeRun : (xs : List A) → Run xs.length (xs.length+1)
  | [] => Run.unit 0
  | _ :: xs =>
    let t := sizeRun xs
    ⟨t.result+1,t.ticks+1,congrArg Nat.succ t.correct,Nat.succ_le_succ t.bound⟩

end JCA.Front

namespace JCA.Front
open DAG

/-- Invoke the body once per coordinate with an explicit counter. -/
def tabulate {A : Type} (n : Nat) (f : Fin n → A) (i m : Nat) (h : i+m = n) :
    Run (List.ofFn fun j : Fin m => f ⟨i+j.val,by omega⟩) (m+1) :=
  match m with
  | 0 => (Run.unit []).change (by simp)
  | m+1 =>
    let t := tabulate n f (i+1) m (by omega)
    let x := f ⟨i,by omega⟩
    ⟨x :: t.result,t.ticks+1,by
      rw [t.correct,List.ofFn_succ]
      congr 1
      · apply congrArg List.ofFn
        funext j
        simp [Nat.add_assoc,Nat.add_comm 1],
      Nat.succ_le_succ t.bound⟩

def enumerate {A : Type} {n : Nat} (f : Fin n → A) : Run (List.ofFn f) (n+1) :=
  (tabulate n f 0 n (Nat.zero_add n)).change (by simp)

end JCA.Front
