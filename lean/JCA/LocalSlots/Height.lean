import JCA.LocalSlots.Vocabulary
import JCA.Restricted.Decorate

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

open Restricted

theorem cut_erased (p : Pattern r H) : Cut p (erased p) := by
  induction p with
  | hole => exact .leaf ..
  | node s f ih => exact .node _ ih

variable (P : Program r X) (syms : Roster S) (k : Nat)

/-- Enumerate schemes in the *actual* signature up to a height bound.
    For each tuple of shapes, enumerate bounded variable assignments
    by the existing pruning procedure. -/
def pool :=
  (Decision.tuples P.xs.items.length (fun _ =>
    Decision.terms P.rank (Flat.letters syms) [()] k)).flatMap Maximal.prunings

variable [DecidableEq S] [DecidableEq X]
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def search := ((pool P syms k).map (unroll P.xs)).find? (check P)

theorem search_sound {q} (h : search P syms k = some q) : Accept P q :=
  (Restricted.check_iff P _).mp (List.find?_some h)

theorem search_complete {q : X → P.Term H} (ok : Accept P q)
    (small : ∀ x, Decision.height (q x) ≤ k) : (search P syms k).isSome = true := by
  let M := tuple P.xs fun x => erased (q x)
  obtain ⟨p,m,e⟩ := Cut.enumeration P.R (tuple P.xs q) M (fun _ => cut_erased _)
  have mem : p ∈ pool P syms k := by
    refine List.mem_flatMap.mpr ⟨M, (Decision.mem_tuples ..).mpr ?_,m⟩
    intro j
    rw [Decision.mem_terms (Flat.all_letters syms),Decision.height_iff]
    simp only [M,tuple,erased,Wide.rename_height]
    exact ⟨small _,fun _ _ => List.mem_singleton.mpr rfl⟩
  rw [search,List.find?_isSome]
  exact ⟨_,List.mem_map.mpr ⟨p,mem,rfl⟩,(Restricted.check_iff P _).mpr
    (accept_eq P (by rw [tuple_unroll,e]) ok)⟩

theorem search_iff {d : Nat} (bound : HeightBound r d k)
    (sep : NoCross P) (ht : Bounded P d) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (search P syms k).isSome = true ↔ Core.Inhabits P syms Γ inv := by
  rw [← exists_iff]
  constructor
  · intro h
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp h
    exact ⟨Nat,_,search_sound P syms k e⟩
  · rintro ⟨_,q,ok⟩
    obtain ⟨_,_,yes,ht⟩ := bound P sep ht q ok
    exact search_complete P syms k yes ht

end JCA.LocalSlots
