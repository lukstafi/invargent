import InvarGenT.Rational.Frame

namespace InvarGenT.Rational

variable {S : Signature} {A B : Axis}

def frontier (xs : List (Tree S A)) :=
  xs.flatMap fun x => (List.range S.bound).map x.child

def fields (xs : List (Tree S A)) :=
  xs.flatMap fun x => (List.range S.bound).map x.field

/-- Rebuild only marked constructor nodes. At an unmarked child reuse
    its old partner if there is one within the copying horizon. Give all
    other children distinct trees containing fresh values. -/
structure Rebuild (S : Signature) (A B : Axis) where
  nodes : List (Tree S A)
  roots : Roots S A B
  horizon : Nat
  live : S.Tag
  inhabited : 0 < S.fields live
  points : Pairs A B
  rename : A.V → B.V
  fresh : Tree S A → B.V

namespace Rebuild
variable (r : Rebuild S A B)

def depth := r.horizon + r.nodes.length

def old (d : Nat) := visible d r.roots

def tracked (x : Tree S A) := x ∈ r.nodes ∨ x ∈ frontier r.nodes

def reuse (x : Tree S A) := ∃ y, (x,y) ∈ r.old r.horizon

def token (x : Tree S A) : Tree S B :=
  .node r.live (fun _ => r.fresh x) (fun _ => .base _ _)

open Classical in
noncomputable def terminal (x : Tree S A) : Tree S B :=
  if m : r.reuse x then Classical.choose m else r.token x

open Classical in
noncomputable def run : Tree S A → Tree S B
  | .node k vals ts =>
    if Tree.node k vals ts ∈ r.nodes then
      .node k (fun i => r.rename (vals i)) (fun j => run (ts j))
    else r.terminal (.node k vals ts)

/-- The old environment must be observed somewhat deeper than the copy
    horizon. An accidental collision with a copied tree could expose a
    whole chain of reconstructed constructors. -/
structure Correct : Prop where
  tags : ∀ {x y}, (x,y) ∈ r.old r.depth → x.tag = y.tag
  same : ∀ {x y z w}, (x,y) ∈ r.old r.depth → (z,w) ∈ r.old r.depth → (x = z ↔ y = w)
  labels : ∀ p ∈ labels (r.old r.depth), p ∈ r.points
  remap : ∀ x ∈ fields r.nodes, (x,r.rename x) ∈ r.points
  equal : ∀ {x y z w}, Seen r.points x y → Seen r.points z w → (x = z ↔ y = w)
  unused : ∀ x ∈ frontier r.nodes, r.fresh x ∉ r.points.map Prod.snd
  unique : ∀ x ∈ frontier r.nodes, ∀ z ∈ frontier r.nodes, r.fresh x = r.fresh z → x = z

variable {r} {x z : Tree S A} {y w : Tree S B}

theorem deep {d : Nat} (le : d ≤ r.depth) (m : (x,y) ∈ r.old d) : (x,y) ∈ r.old r.depth :=
  visible_mono le m

theorem horizon_deep (m : (x,y) ∈ r.old r.horizon) : (x,y) ∈ r.old r.depth :=
  deep (Nat.le_add_right _ _) m

theorem token_field (r : Rebuild S A B) (x : Tree S A) :
    (r.token x).field 0 = r.fresh x := by simp [token,Tree.field,r.inhabited]

theorem live_bound (r : Rebuild S A B) : 0 < S.bound :=
  Nat.lt_of_lt_of_le r.inhabited (S.fields_le r.live)

theorem terminal_case (r : Rebuild S A B) (x : Tree S A) :
    (x,r.terminal x) ∈ r.old r.horizon ∨ r.terminal x = r.token x := by
  unfold terminal
  split
  · rename_i h
    exact .inl (Classical.choose_spec h)
  · exact .inr rfl

theorem terminal_eq (miss : x ∉ r.nodes) : r.run x = r.terminal x := by
  cases x
  rw [run,if_neg miss]

theorem run_tag (m : x ∈ r.nodes) : (r.run x).tag = x.tag := by
  cases x; rw [run,if_pos m]; rfl

theorem run_field (m : x ∈ r.nodes) {i : Nat} (hi : i < S.fields x.tag) :
    (r.run x).field i = r.rename (x.field i) := by
  cases x with
  | node k vals ts =>
    change i < S.fields k at hi
    rw [run,if_pos m,Tree.field,Tree.field,dif_pos hi,dif_pos hi]

theorem run_child (m : x ∈ r.nodes) (i : Nat) :
    (r.run x).child i = r.run (x.child i) := by
  cases x with
  | node k vals ts =>
    rw [run,if_pos m,Tree.child,Tree.child]
    split
    · rfl
    · rw [run,if_pos m]

theorem child_tracked (m : x ∈ r.nodes) {i : Nat} (hi : i < S.args x.tag) :
    r.tracked (x.child i) :=
  .inr (List.mem_flatMap.mpr ⟨x,m,List.mem_map.mpr
    ⟨i,List.mem_range.mpr (Nat.lt_of_lt_of_le hi (S.args_le _)),rfl⟩⟩)

theorem correct_field (ok : r.Correct) (m : x ∈ r.nodes)
    {i : Nat} (hi : i < S.bound) :
    (x.field i,(r.run x).field i) ∈ r.points := by
  have mem : x.field i ∈ fields r.nodes :=
    List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩⟩
  by_cases h : i < S.fields x.tag
  · rw [run_field m h]
    exact ok.remap _ mem
  · have zero {M : Axis} (t : Tree S M) (hz : ¬ i < S.fields t.tag) :
        t.field i = M.cast 0 := by
      cases t; simp only [Tree.tag] at hz; rw [Tree.field,dif_neg hz]
    have hz : ¬ i < S.fields (r.run x).tag := by rwa [run_tag m]
    have e := (ok.equal (.inl (ok.remap _ mem)) (.inr ⟨rfl,rfl⟩)).mp (zero x h)
    rw [zero _ hz,← e]; exact ok.remap _ mem

end Rebuild
end InvarGenT.Rational
