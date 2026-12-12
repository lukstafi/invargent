import JCA.Certificate.Depth

namespace JCA.Certificate
open Pattern

variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {U : Fin n → Prop} {D C : Constraint rank (Fin n)} {B : Bodies rank n}

def names (n : Nat) := List.ofFn (fun i : Fin n => i)

@[simp] theorem mem_names (i : Fin n) : i ∈ names n := List.mem_ofFn.mpr ⟨i,rfl⟩

theorem guided_fin {D : Constraint rank (Fin n)} (h : Holds D η) :
    ∃ ps, Run D ps ∧ ps.length ≤ n := by
  simpa [names] using guided D h (names n) (fun _ _ x _ => mem_names x)

theorem changed_scope (s : Strategy U B) (f : Term rank n → Term rank n)
    (hole : ∀ x, f (.hole x) = .hole x) (scope : ∀ t x, occurs x (f t) → occurs x t) :
    Strategy U (fun i => f (B i)) := by
  constructor
  · intro i h
    exact (congrArg f (s.1 i h)).trans (hole i)
  · exact fun j hj i occ => s.2 _ hj i (scope _ i occ)

namespace Written

variable (W : Written D C) (B : Bodies rank n) (η : Inputs rank n)

def values : List (Tree rank) :=
  List.ofFn η ++ List.ofFn (fun i => (B i).eval η) ++
    W.nodes.map (fun t => (t.sub B).eval η)

@[simp] theorem values_length : (W.values B η).length = n + n + W.nodes.length := by
  simp [values,Nat.add_assoc]

theorem inputs (i : Fin n) : η i ∈ W.values B η :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem bodies (i : Fin n) : (B i).eval η ∈ W.values B η :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem marked {t : Term rank n} (mem : t ∈ W.nodes) : (t.sub B).eval η ∈ W.values B η :=
  List.mem_append_right _ (List.mem_map.mpr ⟨t,mem,rfl⟩)

theorem roots : Marked (· ∈ W.values B η) η (D.map (Eqn.map B)) := by
  intro f mf
  obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mf
  exact W.marked B η (W.premise _ mem).1

def fixed (v : Tree rank) :=
  ∃ (g : S) (args : Fin (rank g) → Term rank n), node g args ∈ W.nodes ∧
    ((node g args).sub B).eval η = v

def plan (packing : Packing rank) (choices : Choices rank)
    (correct : Correct (· ∈ W.values B η) choices) : Plan η where
  packing := packing
  marks := W.values B η
  inputs := W.inputs B η
  fixed := W.fixed B η
  children := by
    intro g xs fix
    obtain ⟨f,args,mem,h⟩ := fix
    have eq := (Tree.node.inj h).1
    subst f
    have same := eq_of_heq (Tree.node.inj h).2
    subst xs
    intro j
    exact W.marked B η (W.closed mem j)
  choices := choices
  correct := correct

/-- A transformation of raw strategy subterms extends to each written
    expression whenever it keeps its explicitly written constructors. -/
def KeepsSyntax (f : Term rank n → Term rank n) :=
  ∀ {g : S} {args : Fin (rank g) → Term rank n}, node g args ∈ W.nodes →
    f ((node g args).sub B) = node g (fun j => f ((args j).sub B))

theorem syntax_sub {f : Term rank n → Term rank n} (ok : W.KeepsSyntax B f)
    (t : Term rank n) (mem : t ∈ W.nodes) :
    t.sub (fun i => f (B i)) = f (t.sub B) := by
  induction t with
  | hole => rfl
  | node g args ih =>
    rw [ok mem,sub]
    congr 1
    funext j; exact ih j (W.closed mem j)

theorem eval_changed {f : Term rank n → Term rank n} (ok : W.KeepsSyntax B f)
    {E : Constraint rank (Fin n)} (part : Contains W.nodes E) (θ : Inputs rank n) :
    Holds (E.map (Eqn.map (fun i => f (B i)))) θ ↔
    ∀ e ∈ E.map (Eqn.map B), (f e.lhs).eval θ = (f e.rhs).eval θ := by
  simp only [Holds,List.forall_mem_map,Eqn.map]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro mem
  rw [W.syntax_sub B ok _ (part e mem).1,W.syntax_sub B ok _ (part e mem).2]

end Written
end JCA.Certificate

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {U : Fin n → Prop} {D C : Constraint rank (Fin n)} {B : Bodies rank n}

def depthBound (n m : Nat) := (n+n+m)*(n+1)

def Shallow (P : Constraint rank (Fin n)) (η : Inputs rank n) (k : Nat) :=
  ∀ e ∈ P, (e.lhs.eval η).depth ≤ k

/-- Depth half of FSCD prop:certificate. Count n prefix coordinates and
    m nodes of the shared term graph for premise and conclusion together.
    The bounds include valuations of every coordinate and written term. -/
theorem shorten (A : Alphabet rank) (W : Written D C) (ok : Good U D C B η) :
    ∃ B' η', Good U D C B' η' ∧
      Shallow (D.map (Eqn.map B')) η' (depthBound n W.nodes.length) ∧
      (∀ x, (η' x).depth ≤ depthBound n W.nodes.length) ∧
      (∀ x, ((B' x).eval η').depth ≤ depthBound n W.nodes.length) ∧
      (∀ t ∈ W.nodes, ((t.sub B').eval η').depth ≤ depthBound n W.nodes.length) := by
  obtain ⟨ps,run,len⟩ := guided_fin ok.active
  have solved := (run.mgu.entails A).mp ok.relevance
  obtain ⟨r,correct,bound,replay⟩ :=
    collect (W.inputs B η) (W.roots B η) ok.active run
  obtain ⟨packing⟩ := packing_of A.base
  let P := W.plan B η packing r correct
  have syn : W.KeepsSyntax B P.project := by
    intro g args mem
    exact P.keep (g := g) (args := fun i => (args i).sub B) ⟨g,args,mem,rfl⟩
  have depth (t : Term rank n) (h : t.eval η ∈ W.values B η) :
      ((P.project t).eval P.witness).depth ≤ depthBound n W.nodes.length := by
    have le := P.depth n (fun v => Nat.le_trans (bound v) len) t h
    have eq : P.marks.length = n+n+W.nodes.length := W.values_length B η
    rw [eq] at le
    exact le
  have all (t : Term rank n) (mem : t ∈ W.nodes) :
      ((t.sub (fun i => P.project (B i))).eval P.witness).depth ≤
        depthBound n W.nodes.length := by
    rw [W.syntax_sub B syn t mem]
    exact depth _ (W.marked B η mem)
  refine ⟨fun i => P.project (B i),P.witness,⟨changed_scope ok.scope _ P.hole P.scope,?_,?_⟩,
    ?_,?_,fun i => depth _ (W.bodies B η i),all⟩
  · exact (W.eval_changed B syn W.premise _).mpr (P.consistency ok.active)
  · intro θ pre
    apply (W.eval_changed B syn W.goal _).mpr
    exact P.relevance θ (replay r (fun _ _ h => h)) solved
      ((W.eval_changed B syn W.premise θ).mp pre)
  · intro f mf
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp mf
    exact all _ (W.premise e mem).1
  · intro x
    have d := depth (.hole x) (W.inputs B η x)
    rwa [P.hole,eval] at d

end JCA.Certificate
