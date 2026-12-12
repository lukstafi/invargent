import JCA.LocalSlots.Profile

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

open Decision

theorem label_height [DecidableEq H] (xs : List H) (p : Pattern r H) :
    height (label xs p) = height p := Restricted.Wide.rename_height _ _

theorem bound_sub (p : Pattern r H) (u : H → Pattern r Z) {n : Nat}
    (h : ∀ z, height (u z) ≤ n) : height (p.sub u) ≤ height p + n := by
  induction p with
  | hole z =>
    exact Nat.le_trans (h z) (Nat.le_add_left _ _)
  | node s args ih =>
    simp only [sub,height,Nat.succ_add,Nat.succ_le_succ_iff]
    apply max_le
    intro d m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    apply Nat.le_trans (ih i)
    apply Nat.add_le_add_right
    exact le_max (List.mem_ofFn.mpr ⟨i,rfl⟩)

def erased (p : Pattern r H) : Pattern r Unit := p.sub (fun _ => hole ())

theorem length_erase (p : Pattern r H) : (erased p).vars.length = p.vars.length := by
  induction p with
  | hole => rfl
  | node s args ih =>
    simp only [erased,sub,vars,Maximal.flatten_length] at *
    simp only [ih]

variable (r) (syms : Roster S) (n : Nat)

def width :=
  ((terms r syms.items [()] n).map fun p => p.vars.length).foldr max 0

theorem width_bound (p : Pattern r H) (h : height p ≤ n) : p.vars.length ≤ width r syms n := by
  have mem : erased p ∈ terms r syms.items [()] n := by
    rw [mem_terms syms.complete,height_iff,erased,Restricted.Wide.rename_height]
    exact ⟨h,fun _ _ => List.mem_singleton.mpr rfl⟩
  rw [← length_erase p]
  exact le_max (List.mem_map.mpr ⟨_,mem,rfl⟩)

def universeTerms := terms r syms.items (List.range (width r syms n)) n

theorem enumerable [DecidableEq H] (p : Pattern r H) (h : height p ≤ n) :
    norm p ∈ universeTerms r syms n := by
  rw [universeTerms,mem_terms syms.complete,norm,height_iff,label_height]
  refine ⟨h,fun j o => ?_⟩
  obtain ⟨z,e,k⟩ := (occurs_sub ..).mp o
  cases (show j = p.vars.idxOf z from k)
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le
    (List.idxOf_lt_length ((mem_vars ..).mpr e)) (width_bound r syms n p h))

def product (xs : List X) : List (X × X) := xs.flatMap fun x => xs.map (fun y => (x,y))

theorem paired {xs : List X} {x y : X} (hx : x ∈ xs) (hy : y ∈ xs) : (x,y) ∈ product xs :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

/-- This potentially huge enumeration is used in the finiteness proof
    only. Computing the profile of an actual position avoids it. -/
def catalog : List (Profile r) := product (product (universeTerms r syms (n+n)))

theorem finite (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]
    (h : Restricted.Bounded P n) (x : X) : profile P x ∈ catalog r syms n := by
  have row (i : Bool) : shape P i x ∈ product (universeTerms r syms (n+n)) :=
    paired
      (enumerable r syms _ _ (Nat.le_trans ((h i).1 x) (Nat.le_add_right _ _)))
      (enumerable r syms _ _ (Nat.le_trans (bound_sub _ _ (h i).2)
        (Nat.add_le_add_right ((h i).1 x) _)))
  exact paired (row false) (row true)

end JCA.LocalSlots
