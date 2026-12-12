import JCA.Thesis.Height

/- Appendix A.4. In the conjunction-only language, the proposed
   interpolation axiom fails already over a zero and a successor. -/
namespace JCA.Thesis.Interpolation
open Tuples
variable {S : Type} {rank : S → Nat} {a b : Tree rank}

private theorem variable_against_node {g : S} {args : Fin (rank g) → Pattern rank Unit}
    (diff : a ≠ b) (left : a = (Pattern.node g args).eval (fun _ => a))
    (right : b = (Pattern.node g args).eval (fun _ => b)) : False := by
  by_cases occurs : (Pattern.node g args).occurs ()
  · obtain ⟨i,hi⟩ := occurs
    have lt : a.nodes < ((Pattern.node g args).eval (fun _ => a)).nodes :=
      Nat.lt_of_le_of_lt (Pattern.occurs_size hi (fun _ => a))
        (Tree.smaller (g := g) (fun j => (args j).eval (fun _ => a)) i)
    rw [← left] at lt
    exact Nat.lt_irrefl _ lt
  · exact diff (left.trans ((Pattern.congr_eval _
      (fun x h => (occurs (by cases x; exact h)).elim)).trans right.symm))

theorem identity {p q : Pattern rank Unit} (diff : a ≠ b)
    (ha : p.eval (fun _ => a) = q.eval (fun _ => a))
    (hb : p.eval (fun _ => b) = q.eval (fun _ => b)) : p = q := by
  induction p generalizing q with
  | hole x =>
    cases q with
    | hole y => rw [show x = y from Subsingleton.elim ..]
    | node => exact (variable_against_node diff ha hb).elim
  | node g args ih =>
    cases q with
    | hole => exact (variable_against_node diff ha.symm hb.symm).elim
    | node f other =>
      have eq := (Tree.node.inj ha).1
      subst f
      congr 1
      funext i
      exact ih i (congrFun (eq_of_heq (Tree.node.inj ha).2) i)
        (congrFun (eq_of_heq (Tree.node.inj hb).2) i)

theorem two_rows (D : Constraint rank Unit) (diff : a ≠ b)
    (ha : Holds D (fun _ => a)) (hb : Holds D (fun _ => b)) :
    ∀ x, Holds D (fun _ => x) := by
  intro x e mem
  rw [identity diff (ha e mem) (hb e mem)]

def arity : Bool → Nat := fun g => if g then 1 else 0
abbrev T := Tree arity
def zero : T := .node false (fun j => nomatch j)
def succ (z : T) : T := .node true (fun _ => z)
theorem succ_inj {u v : T} (h : succ u = succ v) : u = v :=
  congrFun (eq_of_heq (Tree.node.inj h).2) (0 : Fin 1)
theorem nonzero (z : T) : succ z ≠ zero := by intro h; cases h

/-- The antecedent x = succ(z) entails x ≠ zero. No conjunction of
    equations on the common variable x alone interpolates. -/
theorem no_interpolant :
    (∀ x z, x = succ z → x ≠ zero) ∧
    ¬ ∃ D : Constraint arity Unit,
      (∀ x z, x = succ z → Holds D (fun _ => x)) ∧
      (∀ x, Holds D (fun _ => x) → x ≠ zero) := by
  refine ⟨fun _ z e => e.symm ▸ nonzero z,?_⟩
  rintro ⟨D,required,forces⟩
  have ne : succ (succ zero) ≠ succ zero := fun h => nonzero zero (succ_inj h)
  have all := two_rows D ne (required _ _ rfl) (required _ _ rfl)
  exact forces zero (all zero) rfl

/-- The nonempty-target hypothesis on the height theorem is necessary.
    Every member of this infinite strict chain covers the empty relation. -/
def chain : Nat → Pattern arity Unit
  | 0 => .hole ()
  | n+1 => .node true (fun _ => chain n)

theorem chain_eval (n : Nat) (x : T) :
    (chain n).eval (fun _ => succ x) = (chain (n+1)).eval (fun _ => x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg succ ih

theorem chain_strict (n : Nat) :
    Strict (fun _ : Unit => chain n) (fun _ : Unit => chain (n+1)) := by
  constructor
  · rintro r ⟨θ,eq⟩
    have all : θ = fun _ => θ () := by funext i; cases i; rfl
    rw [all] at eq
    exact ⟨fun _ => succ (θ ()),fun i => (eq i).trans (chain_eval _ _).symm⟩
  · intro back
    obtain ⟨θ,h⟩ := back (fun _ => (chain n).eval (fun _ => zero))
      ⟨fun _ => zero,fun _ => rfl⟩
    have clash : (chain n).eval (fun _ => zero) = (chain (n+1)).eval θ := h ()
    clear back h
    induction n with
    | zero => exact nonzero (θ ()) clash.symm
    | succ _ ih => exact ih (succ_inj clash)

end JCA.Thesis.Interpolation
