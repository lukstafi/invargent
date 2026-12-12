import JCA.PairRun.Size
import JCA.PairRun.Bridge

namespace JCA.PairRun
open Words (Signature Letter System Solvable)
variable {S A : Type} {rank : S → Nat} {m : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (d : Nat) (le : ∀ a, f a ≤ d) (lookup : Lookup f d)

theorem bounds (alphabet : List S) (es : System A (Fin m)) :
    let r := run s b f d le lookup es
    let l := Direct.cells es + d
    r.ticks ≤ budget l ∧ r.result.size alphabet ≤ alphabet.length + space l := by
  intro r l
  refine ⟨r.bound,?_⟩
  rw [r.correct]
  exact compile_size s b f d le alphabet es

variable (ne : s.g ≠ b) (inj : ∀ {x y}, f x = f y → x = y) (mono : Monadic.Mono rank)
include ne mono

include inj in
/-- Two numbered plain implications over the chosen target signature.
    The source alphabet need not coincide with the unary symbols. -/
theorem measured (alphabet : List S) (es : System A (Fin m)) :
    let r := run s b f d le lookup es
    let l := Direct.cells es + d
    (r.result.Yes ↔ Solvable es) ∧ r.ticks ≤ budget 1 * (l+1)^3 ∧
      r.result.size alphabet ≤ alphabet.length + space 1 * (l+1)^5 := by
  intro r l
  obtain ⟨time,sz⟩ := bounds s b f d le lookup alphabet es
  exact ⟨by rw [r.correct]; exact reduction s b f ne inj mono es,
    Nat.le_trans time (work_degree _),Nat.le_trans sz (Nat.add_le_add_left (space_degree _) _)⟩

include inj in
theorem measured_fast (alphabet : List S) (es : System A (Fin m)) :
    let r := fast s b f d le es
    let l := Direct.cells es + d
    (r.result.Yes ↔ Solvable es) ∧ r.ticks ≤ budget 1 * (l+1)^3 ∧
      r.result.size alphabet ≤ alphabet.length + space 1 * (l+1)^5 :=
  measured s b f d le (direct f d) ne inj mono alphabet es

theorem measured_numbered (alphabet : List S) (es : System (Fin d) (Fin m)) :
    let r := numbered s b d es
    let l := Direct.cells es + d
    (r.result.Yes ↔ Solvable es) ∧ r.ticks ≤ budget 1 * (l+1)^3 ∧
      r.result.size alphabet ≤ alphabet.length + space 1 * (l+1)^5 :=
  measured_fast s b Fin.val d (fun a => Nat.le_of_lt a.isLt) ne (fun eq => Fin.ext eq)
    mono alphabet es

end JCA.PairRun
