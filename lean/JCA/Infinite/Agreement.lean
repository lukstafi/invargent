import JCA.Infinite.Approximation
import JCA.RationalMGU.Written

namespace JCA.Infinite
open Rational.Closure (terms self)
variable {S X : Type} {rank : S → Nat}

namespace Tree

/-- If two trees differ, a finite address already distinguishes
    them. Retain both paths when constructing the rational graph. -/
theorem distinguish (u v : Tree rank) :
    ∃ keep : List (Tree rank), ∀ xs, (∀ t ∈ keep, t ∈ xs) →
      (approx xs u = approx xs v ↔ u = v) := by
  classical
  by_cases eq : u = v
  · exact ⟨[],fun _ _ => ⟨fun _ => eq, fun h => h ▸ rfl⟩⟩
  have diff : ∃ p, u.val p ≠ v.val p := by
    apply Classical.byContradiction
    intro no
    exact eq (ext (fun p => Classical.byContradiction (fun h => no ⟨p,h⟩)))
  obtain ⟨p,ne⟩ := diff
  refine ⟨visit u p ++ visit v p,?_⟩
  intro xs cover
  constructor
  · intro same
    have left := observe (ts := xs) u p (fun _ h => cover _ (List.mem_append_left _ h))
    have right := observe (ts := xs) v p (fun _ h => cover _ (List.mem_append_right _ h))
    rw [same,right] at left
    exact (ne left.symm).elim
  · intro same; rw [same]

end Tree

variable (θ : X → Tree rank)

/-- On a finite expression, approximation commutes with substitution
    when all constructor values in the expression are retained. -/
theorem evaluate {xs : List (Tree rank)} (p : Pattern rank X)
    (keep : ∀ s ∈ terms p, eval θ s ∈ xs) :
    Rational.eval (fun x => Tree.approx xs (θ x)) p = Tree.approx xs (eval θ p) := by
  induction p with
  | hole x => rfl
  | node f args ih =>
    have h := keep _ (self (.node f args))
    rw [eval] at h
    rw [Rational.eval, eval, Tree.approx_node h]
    apply congrArg
    funext i
    apply ih i
    intro s mem
    apply keep
    rw [terms]
    exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,mem⟩)

def Agrees (E : Constraint rank X) (η : X → Rational.Tree rank) :=
  ∀ e ∈ E, eval θ e.lhs = eval θ e.rhs ↔ Rational.eval η e.lhs = Rational.eval η e.rhs

theorem Agrees.holds {θ : X → Tree rank} {η : X → Rational.Tree rank} {E : Constraint rank X}
    (h : Agrees θ E η) : Holds E θ ↔ Rational.Holds E η :=
  ⟨fun all e mem => (h e mem).mp (all e mem),fun all e mem => (h e mem).mpr (all e mem)⟩

/-- Include values at both sides and at every written subterm.
    An inequality gets an extra pair of paths in the same table. -/
theorem one_equation (e : Eqn rank X) :
    ∃ keep : List (Tree rank), ∀ xs, (∀ t ∈ keep, t ∈ xs) →
      (eval θ e.lhs = eval θ e.rhs ↔
       Rational.eval (fun x => Tree.approx xs (θ x)) e.lhs =
         Rational.eval (fun x => Tree.approx xs (θ x)) e.rhs) := by
  obtain ⟨paths,witness⟩ := Tree.distinguish (eval θ e.lhs) (eval θ e.rhs)
  refine ⟨paths ++ (terms e.lhs ++ terms e.rhs).map (eval θ),?_⟩
  intro xs cover
  have all (s) (mem : s ∈ terms e.lhs ++ terms e.rhs) : eval θ s ∈ xs :=
    cover _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,mem,rfl⟩))
  rw [evaluate θ e.lhs (fun _ h => all _ (List.mem_append_left _ h)),
      evaluate θ e.rhs (fun _ h => all _ (List.mem_append_right _ h))]
  exact (witness xs (fun _ h => cover _ (List.mem_append_left _ h))).symm

theorem retains (E : Constraint rank X) :
    ∃ keep : List (Tree rank), ∀ xs, (∀ t ∈ keep, t ∈ xs) →
      Agrees θ E (fun x => Tree.approx xs (θ x)) := by
  induction E with
  | nil => exact ⟨[],fun _ _ _ h => by cases h⟩
  | cons e rest ih =>
    obtain ⟨a,ha⟩ := one_equation θ e
    obtain ⟨b,hb⟩ := ih
    refine ⟨a ++ b,?_⟩
    intro xs cover f mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ha xs (fun _ h => cover _ (List.mem_append_left _ h))
    · exact hb xs (fun _ h => cover _ (List.mem_append_right _ h)) f m

/-- Every finite set of equation tests has the same entire vector of
    truth values at some rational valuation as at θ. -/
theorem rational_witness (E : Constraint rank X) : ∃ η, Agrees θ E η := by
  obtain ⟨keep,h⟩ := retains θ E
  exact ⟨_,h keep (fun _ m => m)⟩

end JCA.Infinite
