import JCA.Certificate.Bounds

namespace JCA.Certificate
open Pattern Classical
variable {S X : Type} {rank : S → Nat}

def built : Pattern rank X → Bool
  | .hole _ => false
  | .node .. => true

def marks (nodes : List (Pattern rank X)) (v : X → Tree rank) :=
  (nodes.filter built).map (eval v)

/-- Change the root of each value that no written constructor produces.
    At a marked value keep the constructor and recurse on the children. -/
noncomputable def vary (A : Alphabet rank) (ts : List (Tree rank)) : Tree rank → Tree rank
  | .node g args =>
    if Tree.node g args ∈ ts then .node g (fun i => vary A ts (args i))
    else (A.avoid g).choose

variable (A : Alphabet rank) {nodes : List (Pattern rank X)}
    (closed : Closed nodes) (v : X → Tree rank)

include closed in
theorem commutes {p : Pattern rank X} (m : p ∈ nodes) :
    p.eval (vary A (marks nodes v) ∘ v) = vary A (marks nodes v) (p.eval v) := by
  induction p with
  | hole => rfl
  | node g args ih =>
    have yes : (node g args).eval v ∈ marks nodes v :=
      List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,rfl⟩,rfl⟩
    rw [eval] at yes
    rw [eval,eval,vary,if_pos yes]
    congr 1
    funext i
    exact ih i (closed m i)

include closed in
theorem variation {E : Constraint rank X} (written : Contains nodes E) (ok : Holds E v) :
    Holds E (vary A (marks nodes v) ∘ v) := by
  intro e mem
  rw [commutes A closed v (written _ mem).1,commutes A closed v (written _ mem).2,ok _ mem]

/-- All distinct subtrees of a fixed coordinate have to be produced by
    constructor nodes, even if the presentation uses private variables. -/
inductive Covered (ts : List (Tree rank)) : Tree rank → Prop
  | node {g} {args} (root : Tree.node g args ∈ ts) (children : ∀ i, Covered ts (args i)) :
    Covered ts (.node g args)

theorem fixed {ts : List (Tree rank)} {t} (eq : vary A ts t = t) : Covered ts t := by
  induction t with
  | node g args ih =>
    rw [vary] at eq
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
