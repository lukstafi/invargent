import InvarGenT.Shared.Intervals
import InvarGenT.Indexed.Types

namespace InvarGenT.Runtime.Shared
open Indexed Symbolic Symbolic.SortModel

/-- Coordinate 0 is the call instance. Coordinate 1 denotes the
    observed integer. Other coordinates denote zero. -/
structure ContractSpec where
  requirement : List Atom
  guarantee : List Atom

namespace ContractSpec

def atPair (k z : Int) : Val := fun i => if i = 0 then k else if i = 1 then z else 0

variable (s : ContractSpec)

def service : Service where
  pre k := allHold (atPair k 0) s.requirement
  post k z := allHold (atPair k z) s.guarantee

def fix (k z : Indexed.Num) : Indexed.Num → Indexed.Num
  | .var i => if i = 0 then k else if i = 1 then z else .lit (0 : Int)
  | .app op l r => .app op (fix k z l) (fix k z r)
  | u => u

def apply (k z : Indexed.Num) : Atom → Atom
  | .eq a b => .eq (fix k z a) (fix k z b)
  | .le a b => .le (fix k z a) (fix k z b)

theorem fix_val (k z : Indexed.Num) (ρ : Val) (a : Indexed.Num) :
    val ρ (fix k z a) = val (atPair (val ρ k) (val ρ z)) a := by
  induction a with
  | var i => by_cases h : i = 0 <;> by_cases g : i = 1 <;> simp [fix,atPair,val,Term.eval,h,g]
  | app f x y ih jh =>
    unfold val at *
    rw [fix,Term.eval,Term.eval,ih,jh]
  | _ => rfl

theorem all (k z : Indexed.Num) (ρ : Val) (as : List Atom) :
    allHold ρ (as.map (apply k z)) ↔ allHold (atPair (val ρ k) (val ρ z)) as := by
  rw [allHold,List.forall_mem_map]
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  cases a with
  | eq a b =>
    change val ρ (fix k z a) = val ρ (fix k z b) ↔ _
    rw [fix_val,fix_val]; rfl
  | le a b =>
    change val ρ (fix k z a) ≤ val ρ (fix k z b) ↔ _
    rw [fix_val,fix_val]; rfl

def observed : Indexed.Num := .var 1
def num (i : Int) : Indexed.Num := .lit i
def pre (k : Indexed.Num) := s.requirement.map (apply k (num 0))
def post (k : Indexed.Num) := s.guarantee.map (apply k observed)

theorem pre_iff (ρ : Val) (k : Indexed.Num) :
    allHold ρ (s.pre k) ↔ s.service.pre (val ρ k) := all ..

theorem post_iff (ρ : Val) (k : Indexed.Num) :
    allHold ρ (s.post k) ↔ s.service.post (val ρ k) (ρ 1) := all ..

/-- A key term in this obligation selects a contract to test against a
    hypothetical answer. It is never passed to the implementation. -/
def challenge (key : Indexed.Num) : F :=
  .and (tests (s.pre key)) (require (s.post key) (eqn observed (num 0)))

theorem challenge_iff (ρ : Val) (key : Indexed.Num) :
    valid ρ (s.challenge key) ↔ s.service.pre (val ρ key) ∧
      (s.service.post (val ρ key) (ρ 1) → ρ 1 = 0) := by
  change (valid ρ (tests _) ∧ valid ρ (require _ _)) ↔ _
  rw [tests_iff,require_iff,pre_iff,post_iff]
  rfl

theorem checked_challenge {solve : Solver} {n : Nat} {key : Indexed.Num} (trust : Trusted solve)
    (ok : Indexed.run solve n (s.challenge key)) :
    Derives Service.weak s.service.globals s.service.client (.int 0) := by
  have cert (z : Int) := (s.challenge_iff (fun _ => z) key).mp (checked trust ok _)
  exact s.service.complete.mpr (s.service.test_iff_hindsight.mpr
    ⟨⟨_,(cert 0).1⟩,fun z => ⟨_,cert z⟩⟩)

end ContractSpec
end InvarGenT.Runtime.Shared
