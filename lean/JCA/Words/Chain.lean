import JCA.Answers

namespace JCA.Words
variable {S H : Type} {rank : S → Nat}

abbrev Letter (rank : S → Nat) := {s : S // rank s = 1}

def next (a : Letter rank) (t : Tree rank) : Tree rank := .node a.val fun _ => t
def step (a : Letter rank) (p : Pattern rank H) : Pattern rank H := .node a.val fun _ => p

def applyWord : List (Letter rank) → Tree rank → Tree rank
  | [], t => t
  | a :: w, t => next a (applyWord w t)

def spell : List (Letter rank) → Pattern rank H → Pattern rank H
  | [], p => p
  | a :: w, p => step a (spell w p)

@[simp] theorem eval_step (θ : H → Tree rank) (a : Letter rank) (p : Pattern rank H) :
    (step a p).eval θ = next a (p.eval θ) := rfl

@[simp] theorem eval_spell (θ : H → Tree rank) (w : List (Letter rank)) (p : Pattern rank H) :
    (spell w p).eval θ = applyWord w (p.eval θ) := by
  induction w <;> simp_all [spell,applyWord]

theorem apply_append (u v : List (Letter rank)) (t : Tree rank) :
    applyWord (u ++ v) t = applyWord u (applyWord v t) := by
  induction u <;> simp_all [applyWord]

theorem next_inj {a b : Letter rank} {t u : Tree rank} (h : next a t = next b u) :
    a = b ∧ t = u := by
  have same : a = b := Subtype.ext (Tree.node.inj h).1
  subst b
  exact ⟨rfl,congrFun (eq_of_heq (Tree.node.inj h).2) ⟨0,by rw [a.property]; decide⟩⟩

theorem grows (a : Letter rank) (t : Tree rank) : t.nodes < (next a t).nodes :=
  Tree.smaller (g := a.val) (fun _ => t) ⟨0,by rw [a.property]; decide⟩

theorem grows_word (a : Letter rank) (w : List (Letter rank)) (t : Tree rank) :
    t.nodes < (applyWord (a :: w) t).nodes := by
  induction w generalizing a with
  | nil => exact grows _ _
  | cons b w ih => exact Nat.lt_trans (ih b) (grows a _)

theorem left_cancel (u : List (Letter rank)) {t s : Tree rank}
    (h : applyWord u t = applyWord u s) : t = s := by
  induction u with
  | nil => exact h
  | cons a u ih => exact ih (next_inj h).2

/-- Even a nonconstant suffix can be cancelled. A leftover nonempty
    prefix would strictly increase the number of tree nodes. -/
theorem right_cancel {u v : List (Letter rank)} (t : Tree rank)
    (h : applyWord u t = applyWord v t) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons b v =>
      have bigger := grows_word b v t
      exact (Nat.ne_of_lt bigger (congrArg Tree.nodes h)).elim
  | cons a u ih =>
    cases v with
    | nil =>
      have bigger := grows_word a u t
      exact (Nat.ne_of_lt bigger (congrArg Tree.nodes h.symm)).elim
    | cons b v =>
      obtain ⟨rfl,rest⟩ := next_inj h
      exact congrArg (List.cons a) (ih rest)

/-- This is the one place where the target must be monadic. -/
theorem chain (mono : ∀ s, rank s ≤ 1) {p : Pattern rank H} {x : H}
    (hit : Pattern.occurs x p) : ∃ w, p = spell w (.hole x) := by
  induction p with
  | hole y => exact ⟨[],by rw [show x = y from hit]; rfl⟩
  | node s args ih =>
    obtain ⟨i,has⟩ := hit
    have one : rank s = 1 := by have := mono s; have lt := i.isLt; omega
    obtain ⟨w,word⟩ := ih i has
    refine ⟨⟨s,one⟩ :: w,?_⟩
    rw [spell,step]
    congr 1
    funext j
    rw [show j = i by omega]
    exact word

end JCA.Words
