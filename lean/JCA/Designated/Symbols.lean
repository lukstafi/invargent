import JCA.Designated.Common

namespace JCA.Designated.Family
open Pattern Certificate Marks

variable {S X : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}

/-- Beyond the written constructors, one constant and (if it exists)
    one branching letter suffice to present the compressed answer. -/
def extra : Packing rank → List S
  | .branching b z => [b.letter,z.letter]
  | .unary _ z => [z.letter]

def symbols (packing : Packing rank) (nodes : List (Term rank n)) :=
  extra packing ++ nodes.filterMap Marks.root

theorem zero_uses {ss : List S} (z : Zero rank) (h : z.letter ∈ ss) :
    UsesOnly ss (z.term : Term rank n) := by
  refine ⟨h,?_⟩
  intro j
  have := j.isLt
  have := z.nullary
  omega

theorem pack_uses {ss : List S} {f : X → Term rank n} {xs : List X}
    (p : Packing rank) (hit : extra p ⊆ ss)
    (u : ∀ i ∈ xs, UsesOnly ss (f i)) : UsesOnly ss (p.pack f xs) := by
  cases p with
  | branching b z =>
    rw [Packing.pack]
    induction xs with
    | nil => exact zero_uses z (hit (.tail _ (.head _)))
    | cons x xs ih =>
      rw [Branch.pack,Branch.pair,UsesOnly]
      refine ⟨hit (.head _),fun i => ?_⟩
      split
      · exact u x (.head _)
      · exact ih (fun j m => u j (.tail _ m))
  | unary _ z =>
    cases xs with
    | nil => exact zero_uses z (hit (.head _))
    | cons x xs => exact u x (.head _)

theorem project_uses (P : Plan η) (ss : List S) (hit : extra P.packing ⊆ ss)
    (written : ∀ g xs, P.fixed (.node g xs) → g ∈ ss) (t : Term rank n) :
    UsesOnly ss (P.project t) := by
  cases t with
  | hole => simp [UsesOnly]
  | node g args =>
    by_cases h : P.fixed (eval η (node g args))
    · rw [P.keep h]
      exact ⟨written _ _ h,fun i => project_uses P ss hit written (args i)⟩
    · rw [P.skip h]
      apply pack_uses _ hit
      intro ds mem
      exact project_uses P ss hit written (pick ds (node g args))
termination_by Plan.level t η
decreasing_by
  all_goals subst_vars
  · exact Plan.child args _
  · exact (P.selected mem).1

def Small (ss : List S) (k : Nat) (E : System rank n) :=
  Bounded k E ∧ ∀ t ∈ sides E, UsesOnly ss t

theorem hit_search (check : System rank n → Bool) {ss k} {E : System rank n}
    (small : Small ss k E) (ok : check E) : (search check ss k).isSome := by
  have hit : E ∈ systems rank n ss k := by
    rw [systems,lists_iff]
    refine ⟨small.1.1,?_⟩
    have mem (t : Term rank n) (m : t ∈ sides E) : t ∈ Decision.terms rank ss (names n) k :=
      enumerated (small.2 t m) (fun _ _ => mem_names _) (small.1.2 t m)
    intro e m
    exact (atoms_iff _ e).mpr ⟨mem _ (in_sides m).1,mem _ (in_sides m).2⟩
  have found : ((systems rank n ss k).find? check).isSome :=
    Option.isSome_iff_ne_none.mpr fun no => List.find?_eq_none.mp no E hit ok
  cases k with
  | zero => exact found
  | succ k =>
    rw [search]
    split
    · rfl
    · exact found

end JCA.Designated.Family
