import JCA.Pivot

namespace JCA.Decision
open Pattern

variable {S X I : Type} {rank : S → Nat}

/-- A disagreement can rule out every model or suggest a binding.
    The occurs check is performed later, at the point of binding. -/
inductive Comparison (rank : S → Nat) (X : Type) where
  | same
  | clash
  | bind (a : Pivot rank X)

namespace Comparison

def first (f : I → Comparison rank X) : List I → Comparison rank X
  | [] => .same
  | i :: is =>
    match f i with
    | .same => first f is
    | other => other

theorem first_eq (f : I → Comparison rank X) (is : List I) :
    first f is = .same ↔ ∀ i ∈ is, f i = .same := by
  induction is with
  | nil => simp [first]
  | cons i is ih =>
    cases c : f i <;> simp [first,c,ih]

theorem first_ne (f : I → Comparison rank X) (is : List I)
    {c : Comparison rank X} (h : first f is = c) (ne : c ≠ .same) :
    ∃ i ∈ is, f i = c := by
  induction is with
  | nil => exact (ne h.symm).elim
  | cons i is ih =>
    rw [first] at h
    cases e : f i with
    | same =>
      rw [e] at h
      obtain ⟨j,mem,hj⟩ := ih h
      exact ⟨j,.tail _ mem,hj⟩
    | clash | bind => exact ⟨i,.head _,by rw [e] at h ⊢; exact h⟩

def under (i : Nat) : Comparison rank X → Comparison rank X
  | .bind a => .bind { a with path := i :: a.path }
  | other => other

def Spec (p q : Pattern rank X) : Comparison rank X → Prop
  | .same => p = q
  | .clash => ∀ η, p.eval η ≠ q.eval η
  | .bind a => Walk p q a.path a.var a.term

theorem children {g : S} (xs ys : Fin (rank g) → Pattern rank X)
    (f : Fin (rank g) → Comparison rank X) (ok : ∀ i, Spec (xs i) (ys i) (f i)) :
    Spec (node g xs) (node g ys)
      (first (fun i => under i.val (f i)) (List.ofFn id)) := by
  cases e : first _ _ with
  | same =>
    apply congrArg (node g)
    funext i
    have h := (first_eq _ _).mp e i (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have a := ok i
    cases c : f i <;> rw [c] at h a
    · exact a
    · contradiction
    · contradiction
  | clash =>
    obtain ⟨i,_,hi⟩ := first_ne _ _ e (by intro h; cases h)
    have a := ok i
    cases c : f i <;> rw [c] at hi a
    · contradiction
    · intro η eq
      exact a η (congrFun (eq_of_heq (Tree.node.inj eq).2) i)
    · contradiction
  | bind b =>
    obtain ⟨i,_,hi⟩ := first_ne _ _ e (by intro h; cases h)
    have a := ok i
    cases c : f i <;> rw [c] at hi a
    · contradiction
    · contradiction
    · cases hi
      exact Walk.down i a

end Comparison

variable [DecidableEq S] [DecidableEq X]

def compareTerms : Pattern rank X → Pattern rank X → Comparison rank X
  | .hole x, .hole y =>
    if x = y then .same else .bind ⟨[],x,.hole y⟩
  | .hole x, .node g ys => .bind ⟨[],x,.node g ys⟩
  | .node g xs, .hole x => .bind ⟨[],x,.node g xs⟩
  | .node g xs, .node f ys =>
    if h : f = g then
      let zs : Fin (rank g) → Pattern rank X := h ▸ ys
      Comparison.first (fun i => Comparison.under i.val (compareTerms (xs i) (zs i)))
        (List.ofFn id)
    else .clash

theorem compare_spec (p q : Pattern rank X) :
    Comparison.Spec p q (compareTerms p q) := by
  induction p generalizing q with
  | hole x =>
    cases q with
    | hole y =>
      rw [compareTerms]
      split
      · exact congrArg hole (by assumption)
      · exact Walk.left _ _ (fun h => by cases h; contradiction)
    | node => exact Walk.left _ _ (by intro h; cases h)
  | node g xs ih =>
    cases q with
    | hole => exact Walk.right _ _ (by intro h; cases h)
    | node f ys =>
      rw [compareTerms]
      split
      · subst f
        exact Comparison.children xs ys (fun i => compareTerms (xs i) (ys i)) (fun i => ih i _)
      · rename_i ne
        exact fun _ eq => ne (Tree.node.inj eq).1.symm

def scan (D : Constraint rank X) : Comparison rank X :=
  Comparison.first (fun e => compareTerms e.lhs e.rhs) D

theorem scan_same {D : Constraint rank X} (h : scan D = .same) :
    ∀ e ∈ D, e.lhs = e.rhs := by
  intro e m
  have a := compare_spec e.lhs e.rhs
  rw [(Comparison.first_eq _ _).mp h e m] at a
  exact a

theorem scan_clash {D : Constraint rank X} (h : scan D = .clash) :
    ∀ η, ¬ Holds D η := by
  obtain ⟨e,m,a⟩ := Comparison.first_ne _ _ h (by intro h; cases h)
  have t := compare_spec e.lhs e.rhs
  rw [a] at t
  exact fun η sat => t η (sat e m)

theorem scan_bind {D : Constraint rank X} {a : Pivot rank X} (h : scan D = .bind a) :
    a.InSystem D := by
  obtain ⟨e,m,b⟩ := Comparison.first_ne _ _ h (by intro h; cases h)
  have t := compare_spec e.lhs e.rhs
  rw [b] at t
  exact ⟨e,m,t⟩

@[simp] theorem compare_refl (p : Pattern rank X) : compareTerms p p = .same := by
  induction p with
  | hole x => simp [compareTerms]
  | node g xs ih =>
    rw [compareTerms,dif_pos rfl]
    apply (Comparison.first_eq _ _).mpr
    intro i _
    change Comparison.under i.val (compareTerms (xs i) (xs i)) = .same
    rw [ih]
    rfl

theorem scan_iff (D : Constraint rank X) :
    scan D = .same ↔ ∀ e ∈ D, e.lhs = e.rhs := by
  refine ⟨scan_same, fun h => (Comparison.first_eq _ _).mpr ?_⟩
  intro e m
  rw [h e m, compare_refl]

end JCA.Decision
