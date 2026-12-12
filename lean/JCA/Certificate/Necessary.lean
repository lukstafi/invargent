import JCA.Certificate.Bounds

namespace JCA.Certificate
open Pattern Classical
variable {S X : Type} {rank : S → Nat}

def built : Pattern rank X → Bool
  | .hole _ => false
  | .node .. => true

def marks (nodes : List (Pattern rank X)) (v : X → Tree rank) :=
  (nodes.filter built).map (eval v)

/-- Keep each constructor that is observed at this value.
    At an unobserved value the replacement may depend on its root. -/
noncomputable def replace (f : S → Tree rank) (ts : List (Tree rank)) : Tree rank → Tree rank
  | .node g args =>
    if Tree.node g args ∈ ts then .node g (fun i => replace f ts (args i))
    else f g

noncomputable def vary (A : Alphabet rank) := replace fun g => (A.avoid g).choose

variable (A : Alphabet rank) {nodes : List (Pattern rank X)}
    (closed : Closed nodes) (v : X → Tree rank)

include closed in
theorem replace_eval (f : S → Tree rank) {p : Pattern rank X} (m : p ∈ nodes) :
    p.eval (replace f (marks nodes v) ∘ v) = replace f (marks nodes v) (p.eval v) := by
  induction p with
  | hole => rfl
  | node g args ih =>
    have yes : (node g args).eval v ∈ marks nodes v :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,rfl⟩,rfl⟩
    rw [eval] at yes
    rw [eval,eval,replace,if_pos yes]
    congr 1
    funext i
    exact ih i (closed m i)

include closed in
theorem replace_holds (f : S → Tree rank) {E : Constraint rank X} (written : Contains nodes E)
    (ok : Holds E v) : Holds E (replace f (marks nodes v) ∘ v) := by
  intro e mem
  rw [replace_eval closed v f (written _ mem).1,replace_eval closed v f (written _ mem).2,
    ok _ mem]

include closed in
theorem commutes {p : Pattern rank X} (m : p ∈ nodes) :
    p.eval (vary A (marks nodes v) ∘ v) = vary A (marks nodes v) (p.eval v) :=
  replace_eval closed v _ m

include closed in
theorem variation {E : Constraint rank X} (written : Contains nodes E) (ok : Holds E v) :
    Holds E (vary A (marks nodes v) ∘ v) :=
  replace_holds closed v _ written ok

/-- All distinct subtrees of a fixed coordinate have to be produced by
    constructor nodes, even if the presentation uses private variables. -/
inductive Covered (ts : List (Tree rank)) : Tree rank → Prop
  | node {g} {args} (root : Tree.node g args ∈ ts) (children : ∀ i, Covered ts (args i)) :
    Covered ts (.node g args)

theorem fixed {ts : List (Tree rank)} {t} (eq : vary A ts t = t) : Covered ts t := by
  induction t with
  | node g args ih =>
    unfold vary at eq
    rw [replace] at eq
    split at eq
    · rename_i yes
      exact .node yes fun i => ih i (congrFun (eq_of_heq (Tree.node.inj eq).2) i)
    · exact ((A.avoid g).choose_spec args eq).elim

theorem Covered.depth {ts : List (Tree rank)} {t : Tree rank} (h : Covered ts t) :
    t.depth ≤ ts.length := by
  suffices ∀ us : List (Tree rank), (∀ w ∈ ts, w.depth ≤ t.depth → w ∈ us) →
      t.depth ≤ us.length from this ts (fun _ m _ => m)
  induction h with
  | @node g args m _ ih =>
    intro us all
    let root : Tree rank := .node g args
    have mem : root ∈ us := all _ m (Nat.le_refl _)
    have eq : (us.erase root).length + 1 = us.length := by
      have := List.length_pos_of_mem mem
      rw [List.length_erase_of_mem mem]
      omega
    rw [← eq]
    apply Tree.depth_le
    intro i
    apply ih i
    intro u inside le
    have lt : u.depth < root.depth := Nat.lt_of_le_of_lt le (Tree.shallower args i)
    have diff : u ≠ root := fun e => Nat.ne_of_lt lt (congrArg Tree.depth e)
    exact (List.mem_erase_of_ne diff).mpr (all u inside (Nat.le_of_lt lt))

include A closed in
theorem fixed_depth {E : Constraint rank X} (written : Contains nodes E) (ok : Holds E v)
    (x : X) (force : ∀ u, Holds E u → u x = v x) :
    (v x).depth ≤ (nodes.filter built).length := by
  have eq := force _ (variation A closed v written ok)
  have h := fixed A (ts := marks nodes v) (t := v x) eq
  simpa only [marks,List.length_map] using h.depth

end JCA.Certificate

namespace JCA.Certificate
variable {S X B : Type} {rank : S → Nat}

theorem projected_depth (A : Alphabet rank) {E : Constraint rank (X ⊕ B)}
    {nodes : List (Pattern rank (X ⊕ B))} (closed : Closed nodes) (written : Contains nodes E)
    (sat : ∃ g, projects E g) {x : X} {t} (force : ∀ g, projects E g → g x = t) :
    t.depth ≤ (nodes.filter built).length := by
  obtain ⟨g,b,yes⟩ := sat
  have same := force g ⟨b,yes⟩
  rw [← same]
  refine fixed_depth A closed (Sum.elim g b) written yes (.inl x) ?_
  intro u ok
  have eq : projects E (fun i => u (.inl i)) := by
    refine ⟨fun j => u (.inr j),?_⟩
    exact (show Sum.elim (fun i => u (.inl i)) (fun j => u (.inr j)) = u from
      funext fun z => by cases z <;> rfl).symm ▸ ok
  exact (force _ eq).trans same.symm

end JCA.Certificate


namespace JCA.Certificate
variable {S X B : Type} {rank : S → Nat} (z : Zero rank)

def Zero.tree (z : Zero rank) : Tree rank :=
  .node z.letter fun i => Fin.elim0 (Fin.cast z.nullary i)

noncomputable def prune (ts : List (Tree rank)) := replace (fun _ : S => z.tree) ts

theorem prune_depth (ts : List (Tree rank)) (t : Tree rank) :
    (prune z ts t).depth ≤ ts.length + 1 := by
  suffices Covered (z.tree :: ts.map (prune z ts)) (prune z ts t) by
    simpa only [List.length_cons,List.length_map] using this.depth
  induction t with
  | node g args ih =>
    by_cases yes : Tree.node g args ∈ ts
    · have m : prune z ts (.node g args) ∈ z.tree :: ts.map (prune z ts) :=
        .tail _ (List.mem_map.mpr ⟨_,yes,rfl⟩)
      unfold prune at *
      rw [replace,if_pos yes] at m ⊢
      exact .node m ih
    · unfold prune
      rw [replace,if_neg yes]
      exact .node (.head _) fun i => Fin.elim0 (Fin.cast z.nullary i)

include z in
/-- Shrink all values simultaneously. Any additional equalities between
    public variables survive because the same map acts on every value. -/
theorem small_model {nodes : List (Pattern rank (X ⊕ B))} {E : Constraint rank (X ⊕ B)}
    (closed : Closed nodes) (written : Contains nodes E) {a} (sat : projects E a) :
    ∃ f : Tree rank → Tree rank, projects E (f ∘ a) ∧
      ∀ t, (f t).depth ≤ (nodes.filter built).length + 1 := by
  obtain ⟨b,h⟩ := sat
  let v := Sum.elim a b
  let f := prune z (marks nodes v)
  refine ⟨f,⟨f ∘ b,?_⟩,fun t => ?_⟩
  · rw [show Sum.elim (f ∘ a) (f ∘ b) = f ∘ v from funext fun x => by cases x <;> rfl]
    exact replace_holds closed v (fun _ => z.tree) written h
  · simpa only [marks,List.length_map] using prune_depth z (marks nodes v) t

end JCA.Certificate
