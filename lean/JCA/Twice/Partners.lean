import JCA.Twice.Pattern

namespace JCA.Twice
open Words PairWords Pattern
variable {A S : Type} {rank : S → Nat} {m k n : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

def partner (m : Nat) : Address → Address
  | .marker i _ => .output (i+1) 0
  | .output i u => if i < m then .output u 1 else .output (i+2) 0
  | a => a

theorem unique {x y : Wire n} (e : addr x = addr y) : x = y := by
  cases x <;> cases y <;> simp only [addr] at e <;> try contradiction
  all_goals try exact congrArg _ (Fin.ext (by injection e))
  all_goals
    injection e with i j
    obtain rfl := Fin.ext i
    rw [Fin.ext j]

theorem within {a q : Address} (hit : occurs q (fields s.g a)) : q = a :=
  (Monadic.in_word [s.g,s.g] q (hole a)).mp hit

namespace Table
variable (t : Table A m k)

theorem visits {i : Group m k} {u : Nat} {q}
    (hit : occurs q (output s b f t i u)) :
    Address.output i.val u = q ∨ Address.output i.val u = partner m q := by
  rcases cases_group i with ⟨x,rfl⟩|⟨j,r,rfl⟩
  · simp only [output,on_base,data] at hit
    split at hit
    · split at hit
      · exact (no_lift _ _ hit).elim
      · exact .inl (Eq.symm hit)
    · exact .inl (Eq.symm hit)
  simp only [output,on_cell,role] at hit
  split at hit
  · rename_i e
    change q = .output _ _ at hit
    subst q
    right
    rw [partner,if_pos (show (home t.gates j r).val < m from (source (t.gates j) r).isLt),e]
  split at hit
  · rename_i h
    rw [within s hit]
    obtain ⟨rfl,rfl⟩ := h
    right
    rfl
  split at hit
  · rename_i h
    change q = .output _ _ at hit
    subst q
    obtain ⟨rfl,rfl⟩ := h
    right
    rw [partner,if_neg (by simp [cell])]
    rfl
  exact .inl (Eq.symm hit)

theorem locations {x q} (hit : occurs q (pattern s b f t x)) :
    addr x = q ∨ addr x = partner m q := by
  cases x with
  | z | rest => exact .inl (Eq.symm hit)
  | y i j => exact visits s b f t hit
  | h i j =>
    rw [pattern,top] at hit
    split at hit
    · exact .inl (within s hit).symm
    · exact (no_lift _ _ hit).elim

end Table

def AtMostTwo {X B : Type} (P : X → Pattern rank B) :=
  ∀ q x y z, occurs q (P x) → occurs q (P y) → occurs q (P z) → x = y ∨ x = z ∨ y = z

theorem twice (t : Table A m k) : AtMostTwo (t.pattern s b f) := by
  intro q x y z a d e
  rcases Table.locations s b f t a with h|h <;>
    rcases Table.locations s b f t d with i|i <;>
    rcases Table.locations s b f t e with j|j
  all_goals first
    | exact .inl (unique (h.trans i.symm))
    | exact .inr (.inl (unique (h.trans j.symm)))
    | exact .inr (.inr (unique (i.trans j.symm)))

end JCA.Twice
