import JCA.LocalSlots.Height
import JCA.Restricted.Tiny

namespace JCA.LocalSlots.Uniform
open Programs Restricted

variable {S X : Type} {r : S → Nat} (P : Program r X)

def depth :=
  ([false,true].flatMap fun i =>
    (P.xs.items.map fun x => Decision.height (P.K i x)) ++
      (P.beta i).items.map fun y => Decision.height (P.U i y)).foldr max 0

theorem within : Bounded P (depth P) := by
  intro i
  have m : i ∈ [false,true] := by cases i <;> simp
  exact ⟨fun x => le_max (List.mem_flatMap.mpr
      ⟨i,m,List.mem_append_left _ (List.mem_map.mpr ⟨_,P.xs.complete x,rfl⟩)⟩),
    fun y => le_max (List.mem_flatMap.mpr
      ⟨i,m,List.mem_append_right _ (List.mem_map.mpr ⟨_,(P.beta i).complete y,rfl⟩)⟩)⟩

variable {J Z : Type} [DecidableEq J] [DecidableEq Z] [DecidableEq X]
    (M : Chains.System J Z X)

open Binary Binary.Problem

def separateEq {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index) :
    ∀ i, DecidableEq ((Separate.program E).β i) :=
  fun _ => inferInstanceAs (DecidableEq (Separate.Field H I))

def separateParamEq {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index) :
    ∀ i, DecidableEq ((Separate.program E).γ i) := separateEq E

/-- Given a numerical bound as a function of declaration height,
    compile to one public index over a fixed alphabet, then search. -/
def deep (b : Nat → Nat) :=
  letI := separateEq M.compile
  letI := separateParamEq M.compile
  let p := Separate.compile M
  (LocalSlots.search p Tagged.alphabet (b (depth p))).isSome

theorem deep_iff {b : Nat → Nat}
    (bound : ∀ d, HeightBound Tagged.rank d (b d)) :
    deep M b = true ↔ ∃ u, M.Solves u := by
  letI := separateEq M.compile
  letI := separateParamEq M.compile
  obtain ⟨sep,_,h⟩ := Separate.reduction M (fun _ _ => False) (fun _ => True)
  exact (search_iff _ _ _ (bound _) sep (within _) _ _).trans h

attribute [local instance] Decision.termEq

def fieldEq {V Y : Type} [DecidableEq Y] (a : Shallow.Spec V Y) :
    ∀ i, DecidableEq (a.program.β i) :=
  fun _ => inferInstanceAs (DecidableEq a.Field)

def paramEq {V Y : Type} [DecidableEq Y] (a : Shallow.Spec V Y) :
    ∀ i, DecidableEq (a.program.γ i) :=
  fun _ => inferInstanceAs (DecidableEq a.Param)

/-- The dual experiment. Hold every index to height three, with five
    old symbols whose ranks are supplied to the bound. -/
def wide (b : (Shallow.Spec.Sig → Nat) → Nat) :=
  let a := Shallow.spec M.compile
  letI := fieldEq a
  letI := paramEq a
  (LocalSlots.search a.program Shallow.Spec.syms (b a.rank)).isSome

theorem wide_iff {b : (Shallow.Spec.Sig → Nat) → Nat}
    (bound : ∀ k, HeightBound k 3 (b k)) :
    wide M b = true ↔ ∃ u, M.Solves u := by
  letI := fieldEq (Shallow.spec M.compile)
  letI := paramEq (Shallow.spec M.compile)
  obtain ⟨sep,_,ht,h,_⟩ := Shallow.reduction M (fun _ _ => False) (fun _ => True)
  exact (search_iff _ _ _ (bound _) sep ht _ _).trans h

end JCA.LocalSlots.Uniform
