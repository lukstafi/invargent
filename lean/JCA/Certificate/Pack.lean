import JCA.Certificate.Trace

namespace JCA.Certificate
open Pattern
variable {S X : Type} {rank : S → Nat} {n : Nat}

namespace Zero
variable (z : Zero rank)

@[simp] theorem sub (σ : Bodies rank n) : z.term.sub σ = z.term := by
  unfold term
  rw [Pattern.sub]
  congr 1
  funext i
  have h := i.isLt
  have eq := z.nullary
  omega

@[simp] theorem closed (x : X) : ¬ occurs x (z.term : Pattern rank X) := by
  rintro ⟨i,_⟩
  have h := i.isLt
  have eq := z.nullary
  omega

end Zero

/-- A branching symbol can carry a head and a tail, using the tail
    repeatedly for all remaining arguments. -/
structure Branch (rank : S → Nat) where
  letter : S
  enough : 2 ≤ rank letter

namespace Branch
variable (b : Branch rank) (z : Zero rank)

def pair (p q : Term rank n) : Term rank n :=
  .node b.letter (fun i => if i.val = 0 then p else q)

def pack (f : X → Term rank n) : List X → Term rank n
  | [] => z.term
  | x :: xs => b.pair (f x) (pack f xs)

theorem sub_pack (f : X → Term rank n) (xs : List X) (σ : Bodies rank n) :
    (b.pack z f xs).sub σ = b.pack z (fun i => (f i).sub σ) xs := by
  induction xs with
  | nil => simp [pack]
  | cons x xs ih =>
    rw [pack,pack,pair,pair,sub]
    congr 1; funext i; split
    · rfl
    · exact ih

theorem recover {f g : X → Term rank n} {xs : List X} {θ : Inputs rank n}
    (h : (b.pack z f xs).eval θ = (b.pack z g xs).eval θ) :
    ∀ i ∈ xs, (f i).eval θ = (g i).eval θ := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [pack,pack,pair,pair,eval,eval] at h
    have same := eq_of_heq (Tree.node.inj h).2
    have le := b.enough
    intro i mem
    rcases List.mem_cons.mp mem with rfl | hi
    · exact congrFun same ⟨0,by omega⟩
    · exact ih (congrFun same ⟨1,by omega⟩) _ hi

theorem scope {f : X → Term rank n} {xs : List X} {x : Fin n}
    (occ : occurs x (b.pack z f xs)) : ∃ i ∈ xs, occurs x (f i) := by
  induction xs with
  | nil => exact (z.closed x occ).elim
  | cons i xs ih =>
    rw [pack,pair,occurs] at occ
    obtain ⟨j,h⟩ := occ
    split at h
    · exact ⟨i,.head _,h⟩
    · obtain ⟨u,hu,o⟩ := ih h
      exact ⟨u,.tail _ hu,o⟩

theorem depth {f : X → Term rank n} {xs : List X} {k : Nat} {θ : Inputs rank n}
    (h : ∀ i ∈ xs, ((f i).eval θ).depth ≤ k) :
    ((b.pack z f xs).eval θ).depth ≤ k + xs.length + 1 := by
  induction xs with
  | nil => exact Nat.le_trans (z.depth θ) (by omega)
  | cons i xs ih =>
    have tail := ih fun j hj => h j (.tail _ hj)
    rw [pack,pair,eval,List.length_cons]
    apply Tree.depth_le
    intro j
    split
    · exact Nat.le_trans (h _ (.head _)) (by omega)
    · exact tail

end Branch

/-- A single frame interface also covers signatures of constants alone.
    In the monadic case every selected path at a value is the same. -/
inductive Packing (rank : S → Nat) where
  | branching (b : Branch rank) (z : Zero rank)
  | unary (monadic : ∀ g, rank g ≤ 1) (z : Zero rank)

theorem packing_of (base : Tree rank) : Nonempty (Packing rank) := by
  classical
  obtain ⟨z⟩ := has_zero base
  by_cases h : ∃ g, 2 ≤ rank g
  · obtain ⟨g,hg⟩ := h; exact ⟨.branching ⟨g,hg⟩ z⟩
  · exact ⟨.unary (fun g => Nat.le_of_not_gt fun lt => h ⟨g,lt⟩) z⟩

namespace Packing
variable (P : Packing rank)

def pack (f : X → Term rank n) (xs : List X) : Term rank n :=
  match P with
  | .branching b z => b.pack z f xs
  | .unary _ z => match xs with
    | [] => z.term
    | x :: _ => f x

theorem sub_pack (f : X → Term rank n) (xs : List X) (σ : Bodies rank n) :
    (P.pack f xs).sub σ = P.pack (fun i => (f i).sub σ) xs := by
  cases P with
  | branching b z => exact b.sub_pack z f xs σ
  | unary => cases xs <;> simp [pack]

theorem scope {f : X → Term rank n} {xs : List X} {x : Fin n}
    (occ : occurs x (P.pack f xs)) : ∃ i ∈ xs, occurs x (f i) := by
  cases P with
  | branching b z => exact b.scope z occ
  | unary _ z =>
    cases xs with
    | nil => exact (z.closed x occ).elim
    | cons i xs => exact ⟨i,.head _,occ⟩

theorem depth {f : X → Term rank n} {xs : List X} {k : Nat} {θ : Inputs rank n}
    (h : ∀ i ∈ xs, ((f i).eval θ).depth ≤ k) :
    ((P.pack f xs).eval θ).depth ≤ k + xs.length + 1 := by
  cases P with
  | branching b z => exact b.depth z h
  | unary _ z =>
    cases xs with
    | nil => exact Nat.le_trans (z.depth θ) (by omega)
    | cons i xs => exact Nat.le_trans (h i (.head _)) (by omega)

theorem recover {mark : Tree rank → Prop} {v : Tree rank}
    {f g : List Nat → Term rank n} {xs : List (List Nat)} {θ : Inputs rank n}
    (seg : ∀ ds ∈ xs, ∃ w, Segment mark v ds w)
    (h : (P.pack f xs).eval θ = (P.pack g xs).eval θ) :
    ∀ i ∈ xs, (f i).eval θ = (g i).eval θ := by
  cases P with
  | branching b z => exact b.recover z h
  | unary monadic z =>
    cases xs with
    | nil => simp
    | cons ds xs =>
      intro es mem
      obtain ⟨_,a⟩ := seg es mem
      obtain ⟨_,b⟩ := seg ds (.head _)
      rw [a.unary monadic b]
      exact h

theorem congr {f g : X → Term rank n} {xs : List X}
    (h : ∀ i ∈ xs, f i = g i) : P.pack f xs = P.pack g xs := by
  cases P with
  | branching b z =>
    simp only [pack]
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [Branch.pack,Branch.pack,h x (.head _),ih (fun i hi => h i (.tail _ hi))]
  | unary =>
    cases xs with
    | nil => rfl
    | cons i xs => exact h i (.head _)

end Packing
end JCA.Certificate
