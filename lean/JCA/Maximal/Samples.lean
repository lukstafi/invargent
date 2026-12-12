import JCA.Maximal.Several

namespace JCA.Maximal.Samples
open Pattern

variable {S X Y I : Type} {rank : S → Nat} {n : Nat}

def row (Q : Tuple rank n X) (θ : X → Tree rank) : Fin n → Tree rank :=
  fun i => (Q i).eval θ

def Visible (Q : Tuple rank n X) (x : X) := ∃ i, occurs x (Q i)

/-- For every visible residual the sample column varies at its root.
    Two distinct visible residuals have distinct columns. -/
structure Separates (Q : Tuple rank n X) (tests : I → X → Tree rank) : Prop where
  varies : ∀ x, Visible Q x → ∀ g, ∃ i, ∀ args, tests i x ≠ Tree.node g args
  unique : ∀ x y, Visible Q x → Visible Q y → (∀ i, tests i x = tests i y) → x = y

def Exact (Q : Tuple rank n X) (tests : I → X → Tree rank) :=
  ∀ (H : Type) (P : Tuple rank n H), (∀ i, inst P (row Q (tests i))) → Above (inst P) (inst Q)

variable {Q : Tuple rank n X} {tests : I → X → Tree rank}

def Within (Q : Tuple rank n X) (p : Pattern rank X) :=
  ∀ x, occurs x p → Visible Q x

theorem coordinate (Q : Tuple rank n X) (i) : Within Q (Q i) :=
  fun _ h => ⟨i,h⟩

theorem separate [Nonempty I] (s : Separates Q tests) {p q : Pattern rank X}
    (vp : Within Q p) (vq : Within Q q) (eq : ∀ i, p.eval (tests i) = q.eval (tests i)) :
    p = q := by
  obtain ⟨j⟩ := ‹Nonempty I›
  induction p generalizing q with
  | hole x =>
    cases q with
    | hole y => exact congrArg hole (s.unique _ _ (vp _ rfl) (vq _ rfl) eq)
    | node g =>
      obtain ⟨i,no⟩ := s.varies _ (vp x rfl) g
      exact (no _ (eq i)).elim
  | node f ps ih =>
    cases q with
    | hole y =>
      obtain ⟨i,no⟩ := s.varies _ (vq y rfl) f
      exact (no _ (eq i).symm).elim
    | node g qs =>
      cases (Tree.node.inj (eq j)).1
      congr 1
      funext k
      exact ih k (fun _ h => vp _ ⟨k,h⟩) (fun _ h => vq _ ⟨k,h⟩)
        (fun i => congrFun (eq_of_heq (Tree.node.inj (eq i)).2) k)

theorem extract [Nonempty I] (s : Separates Q tests) {p : Pattern rank Y} {q : Pattern rank X}
    {σ : I → Y → Tree rank} (vq : Within Q q)
    (eq : ∀ i, p.eval (σ i) = q.eval (tests i)) {y} (occ : occurs y p) :
    ∃ t, Within Q t ∧ ∀ i, σ i y = t.eval (tests i) := by
  obtain ⟨j⟩ := ‹Nonempty I›
  induction p generalizing q with
  | hole u => cases (show y = u from occ); exact ⟨q,vq,eq⟩
  | node f ps ih =>
    obtain ⟨k,h⟩ := occ
    cases q with
    | hole x =>
      obtain ⟨i,no⟩ := s.varies _ (vq x rfl) f
      exact (no _ (eq i).symm).elim
    | node g qs =>
      cases (Tree.node.inj (eq j)).1
      exact ih k (q := qs k) (fun _ o => vq _ ⟨k,o⟩)
        (fun i => congrFun (eq_of_heq (Tree.node.inj (eq i)).2) k) h

theorem sufficient [Nonempty I] (A : Alphabet rank) (s : Separates Q tests) :
    Exact Q tests := by
  classical
  intro H P hit
  let σ := fun i => (hit i).choose
  let Represents := fun y => ∃ t, Within Q t ∧ ∀ i, σ i y = t.eval (tests i)
  let τ := fun y => if e : Represents y then e.choose else lift A.base
  have chosen {j y} (h : occurs y (P j)) :
      Within Q (τ y) ∧ ∀ i, σ i y = (τ y).eval (tests i) := by
    have e : Represents y := extract s (coordinate Q j)
      (fun i => ((hit i).choose_spec j).symm) h
    rw [show τ y = e.choose from dif_pos e]
    exact e.choose_spec
  refine (match_iff A ..).mpr ⟨τ,?_⟩
  intro j
  apply separate s _ (coordinate Q j)
  · intro i
    rw [eval_sub]
    refine (congr_eval _ ?_).trans ((hit i).choose_spec j).symm
    exact fun _ h => ((chosen h).2 i).symm
  · intro x occ
    obtain ⟨y,h,o⟩ := (occurs_sub ..).mp occ
    exact (chosen h).1 x o

end JCA.Maximal.Samples
