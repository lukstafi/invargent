import JCA.Restricted.Align

namespace JCA.Restricted.Flat
open Programs Pattern

variable {S X Y H B : Type} {r : S → Nat} (P : Program r X)

variable (syms : Roster S)

/-- At each leaf of the unified shape any nullary symbol is possible.
    Variables will be supplied by ordinary prunings. -/
def letters : List (Symbol S) :=
  .tag :: .result :: .arrow :: .field false :: .field true :: syms.items.map .original

theorem all_letters (s : Symbol S) : s ∈ letters syms := by
  rcases s with x|_|(_|_)|_|_ <;> simp [letters,syms.complete]

def names : List (P.Term Unit) :=
  ((letters syms).filter fun s => decide (P.rank s = 0)).map fun s => node s (fun _ => hole ())

def decorate : P.Term B → List (P.Term Unit)
  | hole _ => [hole ()]
  | node s f =>
      if P.rank s = 0 then names P syms
      else (Decision.tuples _ (fun j => decorate (f j))).map (node s)

theorem decoration (m : P.Term B) : ∃ q, q ∈ decorate P syms m := by
  induction m with
  | hole => exact ⟨_,.head _⟩
  | node s f ih =>
    rw [decorate]
    split
    · exact ⟨_,List.mem_map.mpr ⟨.result,List.mem_filter.mpr ⟨all_letters _ _,rfl⟩,rfl⟩⟩
    · exact ⟨_,List.mem_map.mpr ⟨_,(Decision.mem_tuples ..).mpr
        (fun i => (ih i).choose_spec),rfl⟩⟩

variable [DecidableEq S]

theorem decorated (m : P.Term B) (q : P.Term H) (θ : B → P.Ty)
    (same : outline P q = m.eval θ) :
    ∃ p ∈ decorate P syms m, Cut (cut P m q) p := by
  induction m generalizing q with
  | hole => exact ⟨_,.head _,.leaf ..⟩
  | node s f ih =>
    cases q with
    | hole =>
      obtain ⟨p,h⟩ := decoration P syms (node s f)
      exact ⟨_,h,.leaf ..⟩
    | node d g =>
      rw [outline,skeleton] at same
      split at same
      · rename_i leaf
        rw [Program.result_eval] at same
        rw [decorate,if_pos (at_cap P same)]
        refine ⟨_,List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨all_letters _ _,decide_eq_true leaf⟩,rfl⟩,?_⟩
        rw [cut]
        split
        · rename_i e
          subst s
          exact .node _ fun j => by have := j.isLt; omega
        · exact .node _ fun j => by have := j.isLt; omega
      · rename_i branch
        have root := (Tree.node.inj same).1
        subst d
        have eq := eq_of_heq (Tree.node.inj same).2
        have each (j) := ih j (g j) (congrFun eq j)
        rw [cut,dif_pos rfl,decorate,if_neg branch]
        exact ⟨_,List.mem_map.mpr ⟨_,(Decision.mem_tuples ..).mpr
          (fun j => (each j).choose_spec.1),rfl⟩,
          .node _ fun j => (each j).choose_spec.2⟩

def pools (M : X → P.Term B) :=
  (Decision.tuples P.xs.items.length (fun j => decorate P syms (M (P.xs.items.get j)))).flatMap
    Maximal.prunings

theorem enough (flat : Tests P) {Q : X → P.Term H} (ok : Accept P Q)
    {M : X → P.Term B} {σ : ∀ i, P.γ i → P.Term B} (same : Common P M σ)
    (f : inst M (fun x => outline P (Q x))) :
    ∃ V ∈ pools P syms M, ∃ R : X → P.Term (Option H),
      Accept P R ∧ inst (tuple P.xs R) = inst V := by
  have good := sliced P same flat ok f
  obtain ⟨θ,f⟩ := f
  let R := fun x => cut P (M x) (Q x)
  have cover (x : X) := decorated P syms _ _ θ (f x)
  let p := fun x => (cover x).choose
  obtain ⟨V,h,e⟩ := Cut.enumeration P.R (tuple P.xs R) (tuple P.xs p)
    (fun j => (cover _).choose_spec.2)
  exact ⟨_,List.mem_flatMap.mpr ⟨_,(Decision.mem_tuples ..).mpr
    (fun j => (cover _).choose_spec.1),h⟩,_,good,e.symm⟩

end JCA.Restricted.Flat
