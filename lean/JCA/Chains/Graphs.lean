import JCA.Chains.Input

/- A table stores each painted source node once per colour. Tuples
   contribute one cell per coordinate and an empty terminator. -/
namespace JCA.Chains
variable {I C X Y A : Type}

def ChildrenIn (ts : List (Open I C Y)) : Open I C Y → Prop
  | .hole _ => True
  | .node _ xs => ∀ j, xs j ∈ ts

variable {ts : List (Open I C Y)}

theorem children_atom (i : I) (c : C) : ChildrenIn ts (atom i c) :=
  fun j => nomatch j

theorem children_fork {l r : Open I C Y} (hl : l ∈ ts) (hr : r ∈ ts) :
    ChildrenIn ts (fork l r) := by
  intro j
  change (if j.val = 0 then l else r) ∈ ts
  split <;> assumption

theorem children_cell {l r : Open I C Y} (hl : l ∈ ts) (hr : r ∈ ts) :
    ChildrenIn ts (cell l r) := by
  intro j
  change (if j.val = 0 then l else r) ∈ ts
  split <;> assumption

def tupleNodes : List (Open I C Y) → List (Open I C Y)
  | [] => [nil]
  | t :: xs => cell t (pack xs) :: t :: tupleNodes xs

theorem tuple_root (xs : List (Open I C Y)) : pack xs ∈ tupleNodes xs := by
  cases xs <;> exact .head _

@[simp] theorem tuple_length (xs : List (Open I C Y)) :
    (tupleNodes xs).length = 2 * xs.length + 1 := by
  induction xs <;> simp_all [tupleNodes] <;> omega

theorem children_tuple {xs : List (Open I C Y)}
    (terms : ∀ x ∈ xs, ChildrenIn ts x)
    (incl : ∀ t ∈ tupleNodes xs, t ∈ ts) : ∀ t ∈ tupleNodes xs, ChildrenIn ts t := by
  induction xs with
  | nil =>
    intro t h
    cases List.mem_singleton.mp h
    exact fun j => nomatch j
  | cons a xs ih =>
    intro t h
    rcases List.mem_cons.mp h with rfl | rest
    · exact children_cell (incl _ (.tail _ (.head _)))
        (incl _ (.tail _ (.tail _ (tuple_root _))))
    · rcases List.mem_cons.mp rest with rfl | sub
      · exact terms _ (.head _)
      · exact ih (fun _ h => terms _ (.tail _ h))
          (fun _ h => incl _ (.tail _ (.tail _ h))) _ sub

namespace System
variable (R : System I C X) (first : I)

def leftItems : Goal → List (Open I C (I × X))
  | .test => R.goals.items.map fun i => paint i (R.lhs i)
  | .colour | .synchronize => R.data.items.map Pattern.hole

def rightItems : Goal → List (Open I C (I × X))
  | .test => R.goals.items.map fun i => paint i (R.rhs i)
  | .colour => R.data.items.map fun p => atom p.1 R.base
  | .synchronize => R.data.items.map fun p => .hole (first,p.2)

theorem pack_left (g : Goal) : pack (R.leftItems g) = R.leftGoal g := by cases g <;> rfl
theorem pack_right (g : Goal) : pack (R.rightItems first g) = R.rightGoal first g := by
  cases g <;> rfl

def tupleTable := allGoals.items.flatMap fun g =>
  tupleNodes (R.leftItems g) ++ tupleNodes (R.rightItems first g)

theorem left_mem (g : Goal) {t : Open I C (I × X)} (mem : t ∈ tupleNodes (R.leftItems g)) :
    t ∈ R.tupleTable first := List.mem_flatMap.mpr
  ⟨g,allGoals.complete _,List.mem_append_left _ mem⟩

theorem right_mem (g : Goal) {t : Open I C (I × X)}
    (mem : t ∈ tupleNodes (R.rightItems first g)) :
    t ∈ R.tupleTable first := List.mem_flatMap.mpr
  ⟨g,allGoals.complete _,List.mem_append_right _ mem⟩

def ends (r : Rule I C) := [r.left R.base,r.right R.base first]

namespace Input
variable {R : System I C X} {n : Nat} (B : R.Input n)

def written := (R.goals.items.flatMap fun i => B.terms.map (paint i)) ++ R.tupleTable first
def assumptions := (R.goals.items.flatMap fun i => B.ground.map (copy i)) ++
  R.table.flatMap (R.ends first)

theorem painted (i : I) {t} (h : t ∈ B.terms) : paint i t ∈ B.written first :=
  List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i,R.goals.complete _,List.mem_map.mpr ⟨_,h,rfl⟩⟩)

theorem copied (i : I) {t} (h : t ∈ B.ground) : copy i t ∈ B.assumptions first :=
  List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨i,R.goals.complete _,List.mem_map.mpr ⟨_,h,rfl⟩⟩)

theorem children_painted (i : I) {t} (h : t ∈ B.terms) :
    ChildrenIn (B.written first) (paint i t) := by
  cases t with
  | leaf x =>
    cases x with
    | inl => exact children_atom _ _
    | inr => exact True.intro
  | fork l r =>
    exact children_fork (B.painted first i (B.closed _ _ h).1)
      (B.painted first i (B.closed _ _ h).2)

theorem children_copied (i : I) {t} (h : t ∈ B.ground) :
    ChildrenIn (B.assumptions first) (copy i t) := by
  cases t with
  | leaf => exact children_atom _ _
  | fork l r =>
    exact children_fork (B.copied first i (B.closedGround _ _ h).1)
      (B.copied first i (B.closedGround _ _ h).2)

theorem children_left (g : Goal) (t) (h : t ∈ R.leftItems g) :
    ChildrenIn (B.written first) t := by
  cases g <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  · exact B.children_painted first i (B.lhs i)
  · exact True.intro
  · exact True.intro

theorem children_right (g : Goal) (t) (h : t ∈ R.rightItems first g) :
    ChildrenIn (B.written first) t := by
  cases g <;> obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  · exact B.children_painted first i (B.rhs i)
  · exact children_atom _ _
  · exact True.intro

theorem written_closed (t) (mem : t ∈ B.written first) : ChildrenIn (B.written first) t := by
  rcases List.mem_append.mp mem with fromSource | fromTuple
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp fromSource
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp h
    exact B.children_painted first i m
  · obtain ⟨g,_,h⟩ := List.mem_flatMap.mp fromTuple
    rcases List.mem_append.mp h with left | right
    · exact children_tuple (B.children_left first g)
        (fun _ h => List.mem_append_right _ (R.left_mem first g h)) _ left
    · exact children_tuple (B.children_right first g)
        (fun _ h => List.mem_append_right _ (R.right_mem first g h)) _ right

theorem endpoints {r : Rule I C} (h : R.Admissible r) :
    r.left R.base ∈ B.assumptions first ∧ r.right R.base first ∈ B.assumptions first := by
  have mem := (R.table_exact r).mpr h
  exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,mem,.head _⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,mem,.tail _ (.head _)⟩)⟩

theorem assumptions_closed (t) (mem : t ∈ B.assumptions first) :
    ChildrenIn (B.assumptions first) t := by
  rcases List.mem_append.mp mem with fromSource | fromRule
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp fromSource
    obtain ⟨_,m,rfl⟩ := List.mem_map.mp h
    exact B.children_copied first i m
  · obtain ⟨r,m,h⟩ := List.mem_flatMap.mp fromRule
    have ok := (R.table_exact r).mp m
    simp only [ends,List.mem_cons,List.not_mem_nil,or_false] at h
    cases r with
    | use i e =>
      rcases h with rfl | rfl
      · exact B.children_copied first i (B.left i e ok)
      · exact B.children_copied first i (B.right i e ok)
    | squash i =>
      have atomMem := (B.endpoints first ok).2
      rcases h with rfl | rfl
      · exact children_fork atomMem atomMem
      · exact children_atom _ _
    | drop | forget => rcases h with rfl | rfl <;> exact children_atom _ _

end Input
end System
end JCA.Chains
