import JCA.Tiling.Compiler

namespace JCA.Tiling
open Binary.Signature

variable {V X S T' E C' A B : Type}

inductive Flat : Pattern arity V → Prop where
  | var (x) : Flat (.hole x)
  | node (xs : Fin (arity true) → V) : Flat (.node true (fun i => .hole (xs i)))

def Shallow (Q : Constraint arity V) := ∀ e ∈ Q, Flat e.lhs ∧ Flat e.rhs
def InputsOnly (U : V → Prop) (Q : Constraint arity V) :=
  ∀ e ∈ Q, ∀ x, Pattern.occurs x e.lhs ∨ Pattern.occurs x e.rhs → U x

theorem flat_pair (f : X → V) (x y : X) :
    Flat (write f (.fork (.label x) (.label y))) := by
  have h : write f (.fork (.label x) (.label y)) =
      Pattern.node (rank := arity) true (fun i => .hole (if i.val = 0 then f x else f y)) := by
    rw [write]
    congr 1; funext i; split <;> rfl
  rw [h]
  exact .node _

theorem write_inputs (f : X → V) (U : V → Prop) (onlyInputs : ∀ x, U (f x))
    (p : Tiling.Term X) (v : V) (occ : Pattern.occurs v (write f p)) : U v := by
  induction p with
  | atom => obtain ⟨j,_⟩ := occ; nomatch j
  | label x => exact (show v = f x from occ).symm ▸ onlyInputs x
  | fork l r ih jh =>
    rw [write, Pattern.occurs] at occ
    obtain ⟨i,h⟩ := occ
    split at h
    · exact ih h
    · exact jh h

namespace Net
variable (N : Net S T' E C' A B)

theorem rule_flat (f : N.Input → V) (row : Bool) (h : N.Input) :
    Flat (write f (N.rule row h)) := by
  cases h with
  | raw => exact .var _
  | reg k j n =>
    obtain ⟨n,lt⟩ := n
    cases n with
    | zero =>
      change Flat (write f (N.view row (.reg k j ⟨0,lt⟩)))
      rw [view]
      split <;> exact .var _
    | succ n =>
      rw [rule]
      split
      · exact .var _
      · exact flat_pair ..
  | check k j c ok =>
    change Flat (write f (N.view row (.check k j c ok)))
    rw [view]
    split <;> exact .var _
  | transfer e a ok b =>
    change Flat (write f (N.view row (.transfer e a ok b)))
    rw [view]
    split
    · split
      · unfold mapped
        split
        · exact .var _
        · exact flat_pair ..
      · exact .var _
    · exact .var _

namespace Index
variable {N} {F : N.Facts} (J : N.Index F)

theorem shallow_D (row : Bool) : Shallow (J.D row) ∧ InputsOnly J.U (J.D row) := by
  constructor
  · intro e h
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    exact ⟨.var _,N.rule_flat J.input row x⟩
  · intro e h v occ
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
    cases occ with
    | inl a =>
      have eq : v = J.input x := a
      exact eq.symm ▸ J.input_U x
    | inr a => exact write_inputs J.input J.U J.input_U (N.rule row x) v a

end Index
end Net

namespace Torus
variable {n m : Nat} {D : Domino B m} (J : (net n D).Index (Fact n D))

theorem shallow_C (row : Bool) : Shallow (J.C row) := by
  intro e h
  rcases List.mem_append.mp h with core | extra
  · obtain ⟨⟨k|e,b⟩,_,rfl⟩ := List.mem_map.mp core <;> exact ⟨.var _,.var _⟩
  · split at extra
    · obtain ⟨⟨⟨p,q⟩,fact⟩,_,rfl⟩ := List.mem_map.mp extra
      change Fact n D p q at fact
      change Flat (write J.field p) ∧ Flat (write J.field q)
      cases fact with
      | halves | split => exact ⟨.var _,flat_pair ..⟩
      | start | initial => exact ⟨.var _,.var _⟩
    · contradiction

theorem shallow (n : Nat) (D : Domino B m) (tiles : Binary.Cover B) :
    let K := compile n D tiles
    ∀ row, Shallow (K.D row) ∧ InputsOnly K.U (K.D row) ∧ Shallow (K.C row) :=
  fun row => ⟨((compile n D tiles).shallow_D row).1, ((compile n D tiles).shallow_D row).2,
    shallow_C _ row⟩

end Torus
end JCA.Tiling
