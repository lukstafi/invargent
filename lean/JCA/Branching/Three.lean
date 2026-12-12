import JCA.Branching.Boundary

/- What if the translation represents even the sole constant by a
   compound term? First locate the resources available in f(a,a). -/
namespace JCA.Branching.Obstruction
open Pattern Binary.Signature

variable {S V : Type} {r : S → Nat} {A B : Tree r}

abbrev Port := Fin (arity true)
def lo : Port := ⟨0,by decide⟩
def hi : Port := ⟨1,by decide⟩

abbrev Context (r : S → Nat) := Pattern r Port

def Both (p : Context r) := occurs lo p ∧ occurs hi p
def fill (A : Tree r) (p : Context r) := p.eval (fun _ => A)

def Three (A B : Tree r) :=
  ∀ {V : Type} (u v w : V), ∃ q : Pattern r V,
    ∀ θ, q.eval θ = B ↔ θ u = A ∧ θ v = A ∧ θ w = A

theorem node_iff {g : S} (ps : Fin (r g) → Pattern r V) (args : Fin (r g) → Tree r)
    (θ : V → Tree r) :
    eval θ (node g ps) = .node g args ↔ ∀ i, eval θ (ps i) = args i := by
  rw [eval]
  constructor
  · exact fun eq i => congrFun (eq_of_heq (Tree.node.inj eq).2) i
  · exact fun eq => congrArg (Tree.node g) (funext eq)

theorem Three.child {g : S} {args : Fin (r g) → Tree r}
    (no : ¬ Three A (.node g args)) (i : Fin (r g)) : ¬ Three A (args i) := by
  intro yes
  apply no
  intro V u v w
  obtain ⟨q,hq⟩ := yes u v w
  obtain ⟨b,hb⟩ := Sole.splice args i q
  exact ⟨b,fun θ => (hb θ).trans (hq θ)⟩

private def insert (p : Context r) (q t : Pattern r V) :=
  p.sub fun j => if j = lo then q else t

private theorem insert_eq (p : Context r) (q t : Pattern r V) (θ : V → Tree r)
    (l : q.eval θ = A) (m : t.eval θ = A) :
    (insert p q t).eval θ = fill A p := by
  rw [insert,eval_sub,fill]
  apply congr_eval
  intro j _
  split <;> assumption

private theorem insert_lo {p : Context r} (occ : occurs lo p)
    {q t : Pattern r V} {θ : V → Tree r} (hit : (insert p q t).eval θ = fill A p) :
    q.eval θ = A := by
  rw [insert,eval_sub,fill] at hit
  exact recover occ hit

private theorem insert_hi {p : Context r} (occ : occurs hi p)
    {q t : Pattern r V} {θ : V → Tree r} (hit : (insert p q t).eval θ = fill A p) :
    t.eval θ = A := by
  rw [insert,eval_sub,fill] at hit
  exact recover occ hit

/-- If two children both contain both ports, expose two parameters in
    one of the children and a third in the other. -/
theorem both_unique {g : S} {ps : Fin (r g) → Context r}
    (no : ¬ Three A (fill A (.node g ps))) {i j} (one : Both (ps i))
    (other : Both (ps j)) : i = j := by
  apply Classical.byContradiction
  intro ne
  apply no
  intro V u v w
  let ys := fun z => if z = i then insert (ps z) (hole u) (hole v)
                     else insert (ps z) (hole w) (hole w)
  refine ⟨node g ys,?_⟩
  intro θ
  change Tree.node g (fun z => (ys z).eval θ) = .node g (fun z => fill A (ps z)) ↔ _
  constructor
  · intro eq
    have hit (z) : (ys z).eval θ = fill A (ps z) :=
      congrFun (eq_of_heq (Tree.node.inj eq).2) z
    have l := hit i
    have m := hit j
    simp only [ys,if_pos rfl] at l
    simp only [ys,if_neg (Ne.symm ne)] at m
    exact ⟨insert_lo one.1 l,insert_hi one.2 l,insert_lo other.1 m⟩
  · rintro ⟨a,b,c⟩
    congr 1; funext z
    unfold ys
    split
    · exact insert_eq _ _ _ _ a b
    · exact insert_eq _ _ _ _ c c

private theorem spare_index {n : Nat} (wide : 3 ≤ n) (i j : Fin n) :
    ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
  by_cases h : (⟨0,by omega⟩ : Fin n) ≠ i ∧ (⟨0,by omega⟩ : Fin n) ≠ j
  · exact ⟨_,h⟩
  by_cases q : (⟨1,by omega⟩ : Fin n) ≠ i ∧ (⟨1,by omega⟩ : Fin n) ≠ j
  · exact ⟨_,q⟩
  refine ⟨⟨2,wide⟩,?_⟩
  simp only [Ne,Fin.ext_iff] at h q ⊢
  omega

/-- Choose two children witnessing the two argument occurrences. At
    least one other child remains. A leaf there can constrain one extra
    parameter to the actual target constant a, independently of A. -/
theorem spare {g : S} (wide : 3 ≤ r g) {ps : Fin (r g) → Context r}
    {a : Tree r} (unique : Sole a) (A : Tree r) (active : Both (node g ps))
    (q t : Pattern r V) (x : V) :
    ∃ p : Pattern r V, ∀ θ, p.eval θ = fill A (node g ps) ↔
      q.eval θ = A ∧ t.eval θ = A ∧ θ x = a := by
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := active
  obtain ⟨k,ki,kj⟩ := spare_index wide i j
  obtain ⟨m,hm⟩ := unique.one (fill A (ps k)) x
  let ys := fun z => if z = k then m else insert (ps z) q t
  refine ⟨node g ys,?_⟩
  intro θ
  change eval θ (node g ys) = Tree.node g (fun z => fill A (ps z)) ↔ _
  rw [node_iff]
  constructor
  · intro hit
    have l := hit i
    have r := hit j
    simp only [ys,if_neg (Ne.symm ki)] at l
    simp only [ys,if_neg (Ne.symm kj)] at r
    exact ⟨insert_lo hi l,insert_hi hj r,(hm θ).mp (by simpa [ys] using hit k)⟩
  · rintro ⟨l,r,h⟩ z
    unfold ys
    split
    · rename_i eq; subst z; exact (hm θ).mpr h
    · exact insert_eq _ _ _ _ l r

end JCA.Branching.Obstruction
