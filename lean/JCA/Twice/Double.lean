import JCA.Twice.Forced

namespace JCA.Twice.Double
open Words PairWords Certificate Polynomial
variable {S B : Type} {rank : S → Nat} (s : Signature rank) (b : Letter rank)

def code (_ : Unit) := 0

def chain (n : Nat) : Table Unit (n+1) n where
  x := Fin.castSucc
  y := Fin.castSucc
  z := Fin.succ
  literal i := if i = 0 then some [()] else none

theorem short (n : Nat) : (chain n).Short := by
  intro i w h
  simp only [chain] at h
  split at h
  · rw [← Option.some.inj h]; decide
  · contradiction

def tuple (n : Nat) := (chain n).pattern s b code

theorem yes (n : Nat) : Example s b (tuple s b n) := by
  apply Table.complete s b code (chain n) (fun i => List.replicate (2^i.val) ())
  constructor
  · intro j
    simp only [Table.gates,chain,Gate.Holds,Fin.coe_castSucc,Fin.val_succ,
      Nat.pow_succ,Nat.mul_two,Direct.Doubling.replicate]
  · intro i w h
    simp only [chain] at h
    split at h
    · rename_i e
      rw [e,← Option.some.inj h]; rfl
    · contradiction

theorem necessary (n : Nat) (ne : s.g ≠ b) (mono : Monadic.Mono rank)
    {E : Constraint rank (Wire (extent (n+1) n) ⊕ B)} {nodes}
    (closed : Closed nodes) (stored : Contains nodes E)
    (ok : (chain n).Answer s b code E) :
    3*2^n+n+3 ≤ (nodes.filter built).length := by
  obtain ⟨u,step,pin,bound⟩ := Table.lower s b code (chain n) ne mono closed stored ok
  have eq (i : Fin (n+1)) : (u i).length = 3*2^i.val := by
    induction i using Fin.induction with
    | zero => rw [pin 0 [()] (by simp [chain])]; rfl
    | succ i ih =>
      have e : u i.castSucc ++ u i.castSucc = u i.succ := step i
      rw [← e,List.length_append,ih,Fin.coe_castSucc,Fin.val_succ,Nat.pow_succ,
        ← Nat.mul_assoc,Nat.mul_two]
  have h := bound (Fin.last n)
  rwa [eq,Fin.val_last] at h

def allowance (n : Nat) := limit (extent (n+1) n) 0 + 1

def grows : Growth allowance := by
  change Growth (fun n => allowance n)
  simp only [allowance,limit,slots,cellCost,GroupRun.stride,extent]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem degree (n : Nat) : Twice.written s b (tuple s b n) + 1 ≤ allowance 1 * (n+1)^5 :=
  Nat.le_trans (Nat.succ_le_succ (bounded s b code (chain n) (short n) (fun _ => Nat.le_refl 0)))
    (grows.le n)

theorem separation (ne : s.g ≠ b) (mono : Monadic.Mono rank) (c d : Nat) :
    ∃ n, AtMostTwo (tuple s b n) ∧ Example s b (tuple s b n) ∧
      ∀ {B : Type} {E : Constraint rank (Wire (extent (n+1) n) ⊕ B)} {nodes},
      Closed nodes → Contains nodes E → (chain n).Answer s b code E →
      c * (Twice.written s b (tuple s b n) + 1)^d < (nodes.filter built).length := by
  obtain ⟨n,h⟩ := outrun (c * allowance 1 ^ d) (5*d)
  refine ⟨n,twice s b code _,yes s b n,fun closed stored answer => ?_⟩
  apply Nat.lt_of_lt_of_le _ (necessary s b n ne mono closed stored answer)
  apply Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (degree s b n) d))
  rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc]
  omega

end JCA.Twice.Double
