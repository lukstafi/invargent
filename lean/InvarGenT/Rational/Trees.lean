import InvarGenT.Rational.Parallel

namespace InvarGenT.Rational

/-- A finite bound on the number of type arguments and number fields
    of each constructor. Discrete data can be included in the tag.
    A nullary constructor supplies a closed type. -/
structure Signature where
  Tag : Type
  args : Tag → Nat
  fields : Tag → Nat
  bound : Nat
  args_le : ∀ k, args k ≤ bound
  fields_le : ∀ k, fields k ≤ bound
  base : Tag
  nullary : args base = 0

inductive Tree (S : Signature) (A : Axis) where
  | node (k : S.Tag) (v : Fin (S.fields k) → A.V)
      (ts : Fin (S.args k) → Tree S A)

namespace Tree
variable {S : Signature} {A B : Axis}

def base (S : Signature) (A : Axis) : Tree S A :=
  .node S.base (fun _ => A.cast 0) (fun i => False.elim (by
    have := i.isLt
    have := S.nullary
    omega))

def tag : Tree S A → S.Tag
  | .node k _ _ => k

/-- Out-of-range selectors return the parent or zero. -/
def child (i : Nat) : Tree S A → Tree S A
  | .node k v ts => if h : i < S.args k then ts ⟨i,h⟩ else .node k v ts

def field (i : Nat) : Tree S A → A.V
  | .node k v _ => if h : i < S.fields k then v ⟨i,h⟩ else A.cast 0

theorem ext {x y : Tree S A} (same : x.tag = y.tag)
    (values : ∀ i, i < S.fields x.tag → x.field i = y.field i)
    (trees : ∀ i, i < S.args x.tag → x.child i = y.child i) : x = y := by
  obtain ⟨k,v,ts⟩ := x
  obtain ⟨l,w,us⟩ := y
  change k = l at same; subst l
  have veq : v = w := by
    funext i; simpa [field,i.isLt] using values _ i.isLt
  have teq : ts = us := by
    funext i; simpa [child,i.isLt] using trees _ i.isLt
  rw [veq,teq]

def depth : Tree S A → Nat
  | .node _ _ ts => (List.ofFn fun i => depth (ts i)).foldr max 0 + 1

theorem child_smaller (t : Tree S A) {i : Nat} (h : i < S.args t.tag) :
    (t.child i).depth < t.depth := by
  have max_of_mem (n : Nat) (ns : List Nat) (m : n ∈ ns) : n ≤ ns.foldr max 0 := by
    induction ns with
    | nil => contradiction
    | cons a ns ih =>
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)
  obtain ⟨k,v,ts⟩ := t
  change i < S.args k at h
  rw [child,dif_pos h,depth]
  exact Nat.lt_succ_of_le (max_of_mem _ _ (List.mem_ofFn.mpr ⟨_,rfl⟩))

/-- Count only marked depths no larger than the current depth. Along a
    path through marked constructor nodes this integer strictly falls. -/
def remaining (marks : List (Tree S A)) (t : Tree S A) :=
  (marks.filter fun q => q.depth ≤ t.depth).length

theorem remaining_le (marks : List (Tree S A)) (t : Tree S A) :
    remaining marks t ≤ marks.length := List.length_filter_le _ _

theorem remaining_child {marks : List (Tree S A)} {t : Tree S A}
    (m : t ∈ marks) {i : Nat} (h : i < S.args t.tag) :
    remaining marks (t.child i) < remaining marks t := by
  have lt := t.child_smaller h
  let ys := marks.filter fun q => q.depth ≤ t.depth
  have hit : t ∈ ys := List.mem_filter.mpr ⟨m,by simp⟩
  have eq : (ys.filter fun q => q.depth ≤ (t.child i).depth) =
      marks.filter (fun q => q.depth ≤ (t.child i).depth) := by
    unfold ys
    rw [List.filter_filter]
    apply List.filter_congr
    intro q _
    simp
    omega
  unfold remaining
  rw [← eq]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨t,hit,by simpa using lt⟩

end Tree
end InvarGenT.Rational
