import JCA.RationalSearch.Graphs

namespace JCA.RationalSearch
variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]

abbrev Pairs (n : Nat) := List (Fin n × Fin n)

def aligned (R : Pairs n) (a b : Layer rank n) : Bool :=
  if eq : b.1 = a.1 then
    let ys : Fin (rank a.1) → Fin n := eq ▸ b.2
    (range (rank a.1)).items.all (fun j => decide ((a.2 j,ys j) ∈ R))
  else false

theorem aligned_iff {R : Pairs n} {a b : Layer rank n} :
    aligned R a b = true ↔
    ∃ (f : S) (xs ys : Fin (rank f) → Fin n), a = ⟨f,xs⟩ ∧ b = ⟨f,ys⟩ ∧
      ∀ j, (xs j,ys j) ∈ R := by
  constructor
  · obtain ⟨f,xs⟩ := a
    obtain ⟨g,ys⟩ := b
    simp only [aligned]
    split
    · rename_i eq
      subst g
      intro h
      exact ⟨f,xs,ys,rfl,rfl,fun j =>
        of_decide_eq_true (List.all_eq_true.mp h _ ((range _).complete j))⟩
    · intro; contradiction
  · rintro ⟨f,xs,ys,rfl,rfl,h⟩
    simp [aligned,h]

variable (δ : Graph rank n)

def stable (R : Pairs n) (q : Fin n × Fin n) := aligned R (δ q.1) (δ q.2)

/-- Delete pairs with incompatible roots or a separated successor
    pair. Each nonterminal round removes at least one pair. -/
def prune : Nat → Pairs n → Pairs n
  | 0, R => R
  | k+1, R =>
    let next := R.filter (stable δ R)
    if next.length < R.length then prune k next else R

theorem final_stable (R : Pairs n) (k : Nat) (enough : R.length ≤ k) :
    ∀ q ∈ prune δ k R, stable δ (prune δ k R) q = true := by
  induction k generalizing R with
  | zero =>
    have eq : R = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    simp [eq,prune]
  | succ k ih =>
    rw [prune]
    split
    · apply ih; omega
    · rename_i no
      exact List.length_filter_eq_length_iff.mp
        (Nat.le_antisymm (List.length_filter_le _ _) (Nat.le_of_not_gt no))

theorem retain (R : Pairs n) (k : Nat)
    (all : ∀ i j, tree δ i = tree δ j → (i,j) ∈ R) :
    ∀ i j, tree δ i = tree δ j → (i,j) ∈ prune δ k R := by
  induction k generalizing R with
  | zero => exact all
  | succ k ih =>
    rw [prune]
    split
    · apply ih
      intro i j h
      apply List.mem_filter.mpr
      refine ⟨all i j h,aligned_iff.mpr ?_⟩
      have e := (unfold_tree δ i).symm.trans (h.trans (unfold_tree δ j))
      dsimp only
      generalize δ i = a at e ⊢
      generalize δ j = b at e ⊢
      obtain ⟨f,xs⟩ := a
      obtain ⟨g,ys⟩ := b
      have root : f = g := (Rational.Tree.node.inj e).1
      subst g
      exact ⟨f,xs,ys,rfl,rfl,fun s => all _ _
        (congrFun (eq_of_heq (Rational.Tree.node.inj e).2) s)⟩
    · exact all

end JCA.RationalSearch

namespace JCA.RationalSearch
variable {S : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] (δ : Graph rank n)

def pairs (n : Nat) : Pairs n :=
  (range n).items.flatMap fun i => (range n).items.map fun j => (i,j)

def bisim := prune δ (pairs n).length (pairs n)

theorem bisim_iff (i j : Fin n) : (i,j) ∈ bisim δ ↔ tree δ i = tree δ j := by
  constructor
  · intro m
    let R := fun x y => ∃ i j, x = tree δ i ∧ y = tree δ j ∧ (i,j) ∈ bisim δ
    apply Rational.Tree.bisim R _ ⟨i,j,rfl,rfl,m⟩
    rintro _ _ ⟨u,v,rfl,rfl,h⟩
    have stable := final_stable δ _ _ (Nat.le_refl _) (u,v) h
    obtain ⟨f,xs,ys,hx,hy,children⟩ := aligned_iff.mp stable
    refine ⟨f,fun j => tree δ (xs j),fun j => tree δ (ys j),?_,?_,
      fun k => ⟨_,_,rfl,rfl,children k⟩⟩
    · have x := unfold_tree δ u
      change δ u = _ at hx
      rwa [hx] at x
    · have y := unfold_tree δ v
      change δ v = _ at hy
      rwa [hy] at y
  · apply retain δ (pairs n) (pairs n).length
    intro a b _
    exact List.mem_flatMap.mpr ⟨a,(range _).complete _,List.mem_map.mpr
      ⟨b,(range _).complete _,rfl⟩⟩

end JCA.RationalSearch
