import JCA.Repeated.Size

namespace JCA.Repeated
open Binary Branching Pattern Colouring

namespace Template
variable {S : Type} {r : S → Nat} {p : Nat} (T : Template Nat r p)

/-- Written as trees, every increase in the input contributes the same
    positive number of new nodes to the conclusion. -/
def Affine := ∃ slope, 0 < slope ∧ ∀ n, written (T.conclusion n) =
  written (T.conclusion 0) + n * slope

end Template

namespace Size
open History

variable {G S : Type} {L : Layout (G ⊕ Unit)} {k : Nat}
  {r : S → Nat} (P : Padding r) (R : Rules L k)

def count (s : Source L (Fin 6)) :=
  forks (encode L (fun i => .hole (some i)) s)

theorem written_row (s t : Source L (Fin 6)) :
    written (R.row P s t).conclusion =
      1 + ((pairCost L (.inr ()) (Option (Fin 6)) + count s) * r P.f + 1) := by
  let σ := resultAt (h := 6) (k+k+1)
  change 1 + size (write P σ (Rules.goalExpr s)) + 0 = _
  rw [Nat.add_zero,exact_size,Rules.goalExpr,cell,suffix_cost]
  rfl

theorem affine {X : Type} (s : X → Source L (Fin 6)) (t : Source L (Fin 6)) (f : Nat → X)
    (step : Nat) (pos : 0 < step)
    (grows : ∀ n, count (s (f (n+1))) = count (s (f n)) + step) :
    ((R.template P s t).onInput f).Affine := by
  refine ⟨step * r P.f,Nat.mul_pos pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) P.branch),?_⟩
  intro n
  change written (R.row P (s (f n)) t).conclusion =
    written (R.row P (s (f 0)) t).conclusion + n * _
  rw [written_row,written_row]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [grows,Nat.succ_mul,← Nat.add_assoc _ _ step,Nat.add_mul _ step]
    omega

variable {A : Type} [DecidableEq A] (letters : Cover A) (rs : Table A)

def cost (t : Expr A (Fin 6)) := count (L := catalog letters rs) t

def charge := pairCost (catalog letters rs) (.inl none) (Option (Fin 6))

theorem binary_cost (x y : Expr A (Fin 6)) :
    cost letters rs (History.binary x y) = charge letters rs + cost letters rs x + cost letters rs y := by
  let L := catalog letters rs
  let enc := encode L (fun i : Fin 6 => .hole (some i))
  unfold cost count
  rw [History.binary,encode]
  change forks (suffix L 0 (.inl none) (List.ofFn (fun i : Fin 2 =>
    enc (if i.val = 0 then x else y)))) = _
  rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  exact suffix_cost L _ (enc x) (enc y)

end Size
end JCA.Repeated
