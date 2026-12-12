import JCA.DAG.Meter

namespace JCA.Front
open DAG
variable {A B X : Type} {n m k : Nat} {xs ys : List A}

/-- Emit a list directly onto an existing tail. Concatenation only
    composes emitters. The meter charges the visits in each loop. -/
abbrev Stream (xs : List A) (n : Nat) := ∀ tail, Run (xs ++ tail) n

namespace Stream

def weaken (s : Stream xs n) (h : n ≤ m) : Stream xs m := fun t => (s t).weaken h

def finish (s : Stream xs n) : Run xs n :=
  (s []).change (List.append_nil _)

def append (l : Stream xs n) (r : Stream ys m) : Stream (xs ++ ys) (m+n) :=
  fun tail => ((r tail).bind (xs ++ ·) fun t _ => l t).change (List.append_assoc ..).symm

def nil : Stream ([] : List A) 1 := fun t => Run.unit t
def one (x : A) : Stream [x] 1 := fun t => Run.unit (x :: t)

def visit (s : Stream xs n) : Stream xs (n+1) := fun t =>
  let r := s t
  ⟨r.result,r.ticks+1,r.correct,Nat.succ_le_succ r.bound⟩

def collect (f : A → List B) :
    (xs : List A) → (∀ x ∈ xs, Stream (f x) n) → Stream (xs.flatMap f) (scanCost xs.length n)
  | [], _ => weaken nil (by simp [scanCost])
  | x::xs, w =>
    let a := w x (.head _)
    let b := collect f xs (fun y m => w y (.tail _ m))
    weaken (visit (append a b)) (by rw [List.length_cons,scan_succ]; omega)

def loop (f : A → List B) (s : List A) (le : s.length ≤ m)
    (w : ∀ x ∈ s, Stream (f x) n) : Stream (s.flatMap f) (scanCost m n) :=
  weaken (collect f s w) (scan_mono le (Nat.le_refl _))

def use {a : X} (r : Run a m) (f : X → List A)
    (g : ∀ b, b = a → Stream (f b) n) : Stream (f a) (m+n) :=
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
