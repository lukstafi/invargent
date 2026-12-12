import JCA.Terms

namespace JCA
open Pattern
variable {S X Y : Type} {rank : S → Nat}

/-- A recorded descent through equal constructors to a disagreement.
    Its address is relative to the root of the current equation. -/
inductive Walk : Pattern rank X → Pattern rank X → List Nat → X → Pattern rank X → Prop where
  | left (x u) (diff : hole x ≠ u) : Walk (hole x) u [] x u
  | right (x u) (diff : hole x ≠ u) : Walk u (hole x) [] x u
  | down {g : S} {xs ys : Fin (rank g) → Pattern rank X} (i : Fin (rank g))
      {ds x u} (next : Walk (xs i) (ys i) ds x u) :
      Walk (node g xs) (node g ys) (i.val :: ds) x u

namespace Walk

variable {p q u : Pattern rank X} {ds : List Nat} {x : X}

theorem find (diff : p ≠ q) {η : X → Tree rank} (agree : p.eval η = q.eval η) :
    ∃ ds x u, Walk p q ds x u := by
  classical
  induction p generalizing q with
  | hole x => exact ⟨_,_,_,.left x q diff⟩
  | node g xs ih =>
    cases q with
    | hole x => exact ⟨_,_,_,.right x _ (Ne.symm diff)⟩
    | node f ys =>
      have eq := (Tree.node.inj agree).1
      subst f
      have someChild : ∃ i, xs i ≠ ys i := by
        apply Classical.byContradiction
        intro no
        apply diff
        congr 1
        funext i; exact Classical.byContradiction fun ne => no ⟨i,ne⟩
      obtain ⟨i,ne⟩ := someChild
      obtain ⟨_,_,_,walk⟩ := ih i ne (congrFun (eq_of_heq (Tree.node.inj agree).2) i)
      exact ⟨_,_,_,.down i walk⟩

theorem force (w : Walk p q ds x u) {θ : X → Tree rank}
    (same : p.eval θ = q.eval θ) : θ x = u.eval θ := by
  induction w with
  | left => exact same
  | right => exact same.symm
  | down i _ ih => exact ih (congrFun (eq_of_heq (Tree.node.inj same).2) i)

theorem syntactic (w : Walk p q ds x u) {σ : X → Pattern rank Y}
    (same : p.sub σ = q.sub σ) : σ x = u.sub σ := by
  induction w with
  | left => exact same
  | right => exact same.symm
  | down i _ ih => exact ih (congrFun (eq_of_heq (Pattern.node.inj same).2) i)

theorem different (w : Walk p q ds x u) : hole x ≠ u := by
  induction w <;> assumption

theorem absent (w : Walk p q ds x u) {η : X → Tree rank}
    (agree : p.eval η = q.eval η) : ¬ occurs x u := by
  intro h
  have fixed := w.force agree
  cases u with
  | hole y => exact w.different (congrArg _ (show x = y from h))
  | node g args =>
    obtain ⟨i,hi⟩ := h
    have lt := Nat.lt_of_le_of_lt (occurs_size hi η)
      (Tree.smaller (g := g) (fun j => (args j).eval η) i)
    exact Nat.lt_irrefl _ (show (η x).nodes < (η x).nodes from
      Nat.lt_of_lt_of_le lt (Nat.le_of_eq (congrArg Tree.nodes fixed.symm)))

theorem origin (w : Walk p q ds x u) (y : X) (mem : y = x ∨ occurs y u) :
    occurs y p ∨ occurs y q := by
  induction w with
  | left => exact mem
  | right => exact mem.symm
  | down i _ ih =>
    rcases ih mem with h | h
    · exact .inl ⟨i,h⟩
    · exact .inr ⟨i,h⟩

end Walk

structure Pivot (rank : S → Nat) (X : Type) where
  path : List Nat
  var : X
  term : Pattern rank X

namespace Pivot
variable (a : Pivot rank X)

def InEqn (e : Eqn rank X) := Walk e.lhs e.rhs a.path a.var a.term
def InSystem (D : Constraint rank X) := ∃ e ∈ D, a.InEqn e

noncomputable def bind (x : X) : Pattern rank X := by
  classical
  exact if x = a.var then a.term else .hole x

variable {a} {D : Constraint rank X}

theorem preserves (atEq : a.InSystem D) {η : X → Tree rank} (h : Holds D η) :
    (fun x => (a.bind x).eval η) = η := by
  obtain ⟨e,mem,w⟩ := atEq
  funext x
  unfold bind
  split
  · rename_i eq; subst x
    exact (Walk.force w (h e mem)).symm
  · rfl

theorem compatible (atEq : a.InSystem D) {σ : X → Pattern rank Y} (h : Unifies D σ) :
    (fun x => (a.bind x).sub σ) = σ := by
  obtain ⟨e,mem,w⟩ := atEq
  funext x
  unfold bind
  split
  · rename_i eq; subst x
    exact (Walk.syntactic w (h e mem)).symm
  · rfl

theorem next (atEq : a.InSystem D) {η : X → Tree rank} (h : Holds D η) :
    Holds (D.map (Eqn.map a.bind)) η := by
  rw [holds_map, preserves atEq h]
  exact h

end Pivot

def Covers (D : Constraint rank X) (xs : List X) :=
  ∀ e ∈ D, ∀ x, occurs x e.lhs ∨ occurs x e.rhs → x ∈ xs

def variables (D : Constraint rank X) := D.flatMap fun e => e.lhs.vars ++ e.rhs.vars

theorem covered (D : Constraint rank X) : Covers D (variables D) := by
  intro e mem x occ
  exact List.mem_flatMap.mpr ⟨e,mem,by simpa⟩

theorem Pivot.reduces {a : Pivot rank X} {D : Constraint rank X} {xs : List X}
    (atEq : a.InSystem D) (cover : Covers D xs) {η : X → Tree rank} (h : Holds D η) :
    ∃ ys : List X, ys.length < xs.length ∧ Covers (D.map (Eqn.map a.bind)) ys ∧
      ∀ y ∈ ys, y ∈ xs ∧ y ≠ a.var := by
  classical
  obtain ⟨e,mem,w⟩ := atEq
  have has := cover e mem a.var (Walk.origin w _ (.inl rfl))
  let ys := xs.filter (fun x => decide (x ≠ a.var))
  have spec (y) : y ∈ ys ↔ y ∈ xs ∧ y ≠ a.var := by simp [ys]
  refine ⟨ys,?_,?_,fun y => (spec y).mp⟩
  · apply Nat.lt_of_not_ge
    intro le
    have eq : ys = xs := List.filter_sublist.eq_of_length_le le
    exact ((spec _).mp (eq.symm ▸ has)).2 rfl
  · intro f mf y occ
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mf
    apply (spec y).mpr
    have fromBind (x) (old : x ∈ xs) (here : occurs y (a.bind x)) : y ∈ xs ∧ y ≠ a.var := by
      unfold bind at here
      split at here
      · exact ⟨cover e mem y (Walk.origin w _ (.inr here)),
          fun eq => Walk.absent w (h e mem) (eq ▸ here)⟩
      · rename_i ne; cases (show y = x from here); exact ⟨old,ne⟩
    rcases occ with l | r
    · obtain ⟨x,hx,hy⟩ := (occurs_sub b.lhs _ _).mp l
      exact fromBind x (cover b mb x (.inl hx)) hy
    · obtain ⟨x,hx,hy⟩ := (occurs_sub b.rhs _ _).mp r
      exact fromBind x (cover b mb x (.inr hx)) hy

end JCA
