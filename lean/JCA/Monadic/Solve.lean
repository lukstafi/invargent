import JCA.Monadic.Recover
import JCA.Unary.Solver

namespace JCA.Monadic
open Words

abbrev Oracle (A X : Type) := System A X → Option (X → List A)

structure Exact {A X : Type} (ask : Oracle A X) : Prop where
  good : ∀ {sys σ}, ask sys = some σ → Satisfies σ sys
  full : ∀ sys, Solvable sys → (ask sys).isSome

variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (symbols : List S) (is : List I) (D C : I → Constraint rank (Fin n))
    (ask : Oracle (Letter rank) (Variables (Fin n) I))

def tryTips (tips : Tips rank n) :=
  ((compile U tips mono is D C).findSome? ask).map (decode U tips)

def solve := (assignments U symbols).findSome? (tryTips U mono is D C ask)

variable {U mono symbols is D C ask} (alphabet : Alphabet rank)
    (cover : ∀ i, i ∈ is) (all : ∀ s, s ∈ symbols) (exactAnswer : Exact ask)
include alphabet cover all exactAnswer

theorem sound {E} (yes : solve U mono symbols is D C ask = some E) :
    JCA.Valid U E ∧ Answers D C (projects E) := by
  obtain ⟨tips,m,ok⟩ := List.exists_of_findSome?_eq_some yes
  obtain ⟨σ,eq,rfl⟩ := Option.map_eq_some'.mp ok
  obtain ⟨sys,mem,yes⟩ := List.exists_of_findSome?_eq_some eq
  exact decode_ok (D := D) (C := C) (mono := mono) alphabet cover
    ((includes _ _ all _).mp m) ⟨sys,mem,exactAnswer.good yes⟩

theorem solve_iff :
    (solve U mono symbols is D C ask).isSome ↔ HasPrefixAnswer U D C := by
  constructor
  · intro yes
    obtain ⟨E,h⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨Fin n,E,sound alphabet cover all exactAnswer h⟩
  · intro yes
    obtain ⟨sys,m,h⟩ := (reduction U mono symbols is D C alphabet all cover).mp yes
    obtain ⟨tips,mem,hit⟩ := List.mem_flatMap.mp m
    have some := exactAnswer.full _ h
    cases e : solve U mono symbols is D C ask with
    | some => rfl
    | none =>
      have miss := List.findSome?_eq_none_iff.mp e tips mem
      unfold tryTips at miss
      rw [List.findSome?_eq_none_iff.mp (Option.map_eq_none'.mp miss) sys hit] at some
      contradiction

end JCA.Monadic

namespace JCA.Monadic
open Words
variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq I]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (symbols : List S) (is : List I) (D C : I → Constraint rank (Fin n))

def oneLetter := solve U mono symbols is D C Unary.solve

variable [Subsingleton (Letter rank)]

theorem oneLetter_iff (alphabet : Alphabet rank) (all : ∀ s, s ∈ symbols)
    (cover : ∀ i, i ∈ is) :
    (oneLetter U mono symbols is D C).isSome ↔ HasPrefixAnswer U D C :=
  solve_iff alphabet cover all (ask := Unary.solve)
    ⟨fun h => Unary.sound h,fun s => (Unary.solve_iff s).mpr⟩

theorem oneLetter_sound (alphabet : Alphabet rank) (all : ∀ s, s ∈ symbols)
    (cover : ∀ i, i ∈ is) {E} (yes : oneLetter U mono symbols is D C = some E) :
    JCA.Valid U E ∧ Answers D C (projects E) :=
  sound alphabet cover all (ask := Unary.solve)
    ⟨fun h => Unary.sound h,fun s => (Unary.solve_iff s).mpr⟩ yes

end JCA.Monadic
