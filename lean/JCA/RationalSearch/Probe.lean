import JCA.RationalSearch.Program
import JCA.RationalSearch.Reflect

namespace JCA.RationalSearch.Program
open Merge
variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (P : Program rank n) (A : Alphabet S)

def probes (A : Alphabet S) (n : Nat) : List (Fin n → S) :=
  (fun _ => A.b) :: (range n).items.map fun i j => if j = i then A.a else A.b

def graph (β : Fin n → S) : Graph rank n :=
  fun i => (P.form i).getD ⟨β i,fun _ => i⟩

theorem model (ok : P.compatible = true) (β : Fin n → S) :
    P.Model (tree (P.graph β) ∘ P.cls) := by
  constructor
  · intro r m
    simp only [Function.comp_apply]
    rw [unfold_tree]
    have eq : P.graph β (P.cls r.out) = P.mapped r := by
      rw [graph,P.at_row ok m]; rfl
    rw [eq]
    rfl
  · intro p m
    exact congrArg (tree (P.graph β)) (solved P.demands p (List.mem_append_left _ m))

theorem forced {z : Fin n → Rational.Tree rank} (h : P.Model z)
    {i : Fin n} {l : Layer rank n} (fix : P.form i = some l) :
    z i = Rational.Tree.node l.1 (fun j => z (l.2 j)) := by
  obtain ⟨r,eq,rfl⟩ := Option.map_eq_some'.mp fix
  have a := List.find?_some eq
  have k : P.cls r.out = i := of_decide_eq_true a
  have m : r ∈ P.rows := List.mem_of_find?_eq_some eq
  rw [← k,h.respects _,h.1 _ m]
  exact congrArg (Rational.Tree.node _) (funext fun j => (h.respects _).symm)

def Same (i j : Fin n) := ∀ β ∈ probes A n, tree (P.graph β) i = tree (P.graph β) j

theorem heads {i j : Fin n} (same : P.Same A i j) {β} (m : β ∈ probes A n) :
    (P.graph β i).1 = (P.graph β j).1 := by
  have eq := same β m
  rw [unfold_tree,unfold_tree _ j] at eq
  exact (Rational.Tree.node.inj eq).1

/-- To test a free state, change just its root. No other state's
    immediate observation changes. -/
theorem built {i j : Fin n} (same : P.Same A i j) (ne : i ≠ j) :
    ∃ l, P.form i = some l := by
  cases e : P.form i with
  | some l => exact ⟨l,rfl⟩
  | none =>
    have a := P.heads A same (.head _)
    have b := P.heads A same (List.Mem.tail _ (List.mem_map.mpr
      ⟨i,(range n).complete i,rfl⟩))
    simp only [graph,e,Option.getD_none,if_pos rfl,if_neg (Ne.symm ne)] at a b
    rw [if_neg (Ne.symm ne)] at b
    exact (A.ne (b.trans a.symm)).elim

def Relation (z : Fin n → Rational.Tree rank) (x y : Rational.Tree rank) :=
  x = y ∨ ∃ i j, x = z i ∧ y = z j ∧ P.Same A i j

theorem reflect {z : Fin n → Rational.Tree rank} (h : P.Model z)
    {i j : Fin n} (same : P.Same A i j) : z i = z j := by
  apply Rational.Tree.bisim (P.Relation A z) _ (.inr ⟨i,j,rfl,rfl,same⟩)
  rintro x y (rfl | ⟨a,b,rfl,rfl,s⟩)
  · obtain ⟨f,ts,rfl⟩ := Rational.Tree.cases x
    exact ⟨f,ts,ts,rfl,rfl,fun _ => .inl rfl⟩
  by_cases eq : a = b
  · subst b
    obtain ⟨f,ts,e⟩ := Rational.Tree.cases (z a)
    exact ⟨f,ts,ts,e,e,fun _ => .inl rfl⟩
  obtain ⟨⟨f,as⟩,ha⟩ := P.built A s eq
  obtain ⟨⟨g,bs⟩,hb⟩ := P.built A (fun β m => (s β m).symm) (Ne.symm eq)
  have heads := P.heads A s (.head _)
  simp only [graph,ha,hb,Option.getD_some] at heads
  subst g
  refine ⟨f,fun k => z (as k),fun k => z (bs k),P.forced h ha,P.forced h hb,?_⟩
  intro k
  refine .inr ⟨as k,bs k,rfl,rfl,?_⟩
  intro β m
  have step := s β m
  rw [unfold_tree,unfold_tree _ b] at step
  have ea : P.graph β a = ⟨f,as⟩ := by rw [graph,ha]; rfl
  have eb : P.graph β b = ⟨f,bs⟩ := by rw [graph,hb]; rfl
  rw [ea,eb] at step
  exact congrFun (eq_of_heq (Rational.Tree.node.inj step).2) k

end JCA.RationalSearch.Program
