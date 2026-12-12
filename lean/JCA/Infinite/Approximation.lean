import JCA.Infinite.Trees

namespace JCA.Infinite.Tree
variable {S : Type} {rank : S → Nat}

noncomputable def label (u : Tree rank) := (cases u).choose
noncomputable def children (u : Tree rank) : Fin (rank (label u)) → Tree rank :=
  (cases u).choose_spec.choose

theorem equation (u : Tree rank) : u = node (label u) (children u) :=
  (cases u).choose_spec.choose_spec

/-- The graph retains the designated values. All other edges point
    to a single extra state, which may itself have a cycle. -/
abbrev State (base : Tree rank) (ts : List (Tree rank)) :=
  {u : Tree rank // u ∈ base :: ts}

noncomputable def locate (base : Tree rank) (ts : List (Tree rank)) (u : Tree rank) :
    State base ts := by
  classical
  exact if h : u ∈ ts then ⟨u,.tail base h⟩ else ⟨base,.head _⟩

noncomputable def step (base : Tree rank) (ts : List (Tree rank)) (q : State base ts) :
    Σ f : S, Fin (rank f) → State base ts :=
  ⟨label q.val,fun i => locate base ts (children q.val i)⟩

noncomputable def graph (base : Tree rank) (ts : List (Tree rank)) (u : Tree rank) :=
  Rational.Tree.coiter (step base ts) (base :: ts).attach
    (List.mem_attach _) (locate base ts u)

theorem graph_eq {ts : List (Tree rank)} {u : Tree rank} (base : Tree rank) (h : u ∈ ts) :
    graph base ts u = Rational.Tree.node (label u) (fun i => graph base ts (children u i)) := by
  unfold graph
  rw [Rational.Tree.unfold_coiter]
  have eq : (locate base ts u).val = u := by simp [locate,h]
  exact congrArg (fun v => Rational.Tree.node (label v) (fun i => graph base ts (children v i))) eq

/-- No inhabitance condition on the alphabet. An input tree itself
    witnesses nonemptiness. Proof irrelevance fixes the same fallback
    state for all inputs. -/
noncomputable def approx (ts : List (Tree rank)) (u : Tree rank) :=
  graph (Classical.choice (show Nonempty (Tree rank) from ⟨u⟩)) ts u

theorem approx_at {ts : List (Tree rank)} {v : Tree rank}
    {f : S} {xs : Fin (rank f) → Tree rank} (hv : v ∈ ts) (e : v = node f xs) :
    approx ts v = Rational.Tree.node f (fun i => approx ts (xs i)) := by
  obtain ⟨rfl,ha⟩ := node.inj ((equation v).symm.trans e)
  cases eq_of_heq ha
  exact graph_eq _ hv

theorem approx_node {ts : List (Tree rank)} {f : S} {xs : Fin (rank f) → Tree rank}
    (h : node f xs ∈ ts) :
    approx ts (node f xs) = Rational.Tree.node f (fun i => approx ts (xs i)) :=
  approx_at h rfl

/-- The finite set of subtrees crossed by one address. -/
noncomputable def visit (u : Tree rank) : List Nat → List (Tree rank)
  | [] => [u]
  | j::p => u :: if h : j < rank (label u) then visit (children u ⟨j,h⟩) p else []

theorem observe {ts : List (Tree rank)} (u : Tree rank) (p : List Nat)
    (kept : ∀ t ∈ visit u p, t ∈ ts) :
    (approx ts u).val p = u.val p := by
  have mem : u ∈ ts := kept _ (by cases p <;> exact .head _)
  induction p generalizing u with
  | nil =>
    unfold approx
    rw [graph_eq _ mem]
    exact (congrArg (fun v : Tree rank => v.val []) (equation u)).symm
  | cons j p ih =>
    have ev : u.val (j :: p) = (node (label u) (children u)).val (j :: p) :=
      congrArg (fun v : Tree rank => v.val (j :: p)) (equation u)
    unfold approx
    rw [graph_eq _ mem,ev]
    simp only [Rational.Tree.node,node,Rational.layer]
    split
    · rename_i inRange
      have step (t) (h : t ∈ visit (children u ⟨j,inRange⟩) p) : t ∈ ts :=
        kept t (by rw [visit,dif_pos inRange]; exact .tail _ h)
      exact ih _ step (step _ (by cases p <;> exact .head _))
    · rfl

end JCA.Infinite.Tree
