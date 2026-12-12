import InvarGenT.Indexed.Program
import InvarGenT.Closure.Sound

namespace InvarGenT.Indexed
open Symbolic Runtime

def declared (ds : List Decl) (k : Ctor) := ∃ d ∈ ds, d.ctor = k

def ruleGoal (labels : List Nat) (d : Decl) : F :=
  require (d.guard ++ (List.ofFn d.field).flatMap (bounds labels))
    (le (.lit (0 : Int)) d.result)

def infer (solve : Solver) (fuel : Nat) (ds : List Decl) : Closure.Search Nat where
  pool := (ds.map Decl.tag).eraseDups
  ask old b :=
    if ds.all (fun d => d.tag != b || run solve fuel (ruleGoal old d)) then .proved
    else .unknown

def result (solve : Solver) (fuel : Nat) (ds : List Decl) :=
  (infer solve fuel ds).solve.1

def lower (b : Nat) := invariant [b]

theorem lower_iff (old : List Nat) (t : Ty) :
    Closure.Facts lower old t ↔ invariant old t := by
  cases t with
  | data k ts ns =>
    cases ts with
    | cons => simp [Closure.Facts,lower,invariant]
    | nil =>
      cases ns with
      | nil => simp [Closure.Facts,lower,invariant]
      | cons n ns =>
        cases ns with
        | cons => simp [Closure.Facts,lower,invariant]
        | nil =>
          simp [Closure.Facts,lower,invariant]
          exact ⟨fun h m => h _ m rfl,fun h i m eq => h (eq.symm ▸ m)⟩
  | _ => simp [Closure.Facts,lower,invariant]

theorem reliable {solve : Solver} (trust : Trusted solve) (fuel : Nat) (ds : List Decl) :
    Closure.Search.Reliable (Rule (declared ds)) lower (infer solve fuel ds) := by
  intro old b _ yes t slots rule prev
  cases rule with
  | integer | boolean | arrow => trivial
  | @block k m τ own guard =>
    obtain ⟨d,mem,rfl⟩ := own
    have all : ds.all (fun d => d.tag != b || run solve fuel (ruleGoal old d)) := by
      dsimp only [infer] at yes
      split at yes
      · assumption
      · contradiction
    have pass := List.all_eq_true.mp all d mem
    change d.tag ∈ [b] → (0 : Int) ≤ m
    intro eq
    obtain rfl := List.mem_singleton.mp eq
    have check := checked trust ((Bool.or_eq_true ..).mp pass |>.resolve_left (by simp)) τ
    have fields : allHold τ ((List.ofFn d.field).flatMap (bounds old)) := by
      rw [all_heads]
      intro u hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      exact (bounds_iff ..).mpr ((lower_iff _ _).mp
        (prev _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
    have h : (0 : Int) ≤ val τ d.result :=
      (require_iff ..).mp check ((all_append ..).mpr ⟨guard.2,fields⟩)
    exact Eq.mp (congrArg (fun n : Int => 0 ≤ n) guard.1) h

theorem accurate {V : Type} {heap : Heap V} {ext : External} {ds : List Decl}
    {solve : Solver} (trust : Trusted solve) (fuel : Nat) (coverage : Covered heap (declared ds)) :
    Accurate (invariant (result solve fuel ds)) ext heap := by
  intro v t hv
  apply (lower_iff _ _).mp
  exact (infer solve fuel ds).holds _ _ (heap_unfolds coverage) (reliable trust fuel ds) v t hv

end InvarGenT.Indexed
