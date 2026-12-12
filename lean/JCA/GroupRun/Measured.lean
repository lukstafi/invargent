import JCA.GroupRun.Size

namespace JCA.GroupRun
open Words (Signature Letter System Solvable)
variable {S : Type} {rank : S → Nat} {m : Nat} (s : Signature rank) (b : Letter rank)

theorem last_empty (p : Packet rank) : p.C (some true) = [] := rfl
theorem three_rows : Packet.order.length = 3 := rfl

theorem bounds (alphabet : List S) (es : System (Letter rank) (Fin m)) :
    let r := run s b es
    let l := Direct.cells es
    r.ticks ≤ budget l ∧ r.result.size alphabet ≤ alphabet.length + space l := by
  intro r l
  refine ⟨r.bound,?_⟩
  rw [r.correct]
  exact compile_size ..

/-- Three plain implications over the original signature. Count the
    work of the shared representation and the size of its unfolding. -/
theorem measured (mono : Monadic.Mono rank) (diff : s.g ≠ b)
    (alphabet : List S) (es : System (Letter rank) (Fin m)) :
    let r := run s b es
    let l := Direct.cells es
    (r.result.Yes ↔ Solvable es) ∧
      r.ticks ≤ budget 1 * (l+1)^3 ∧
      r.result.size alphabet ≤ alphabet.length + space 1 * (l+1)^5 := by
  intro r l
  obtain ⟨time,sz⟩ := bounds s b alphabet es
  exact ⟨by rw [r.correct]; exact reduction s b mono diff es,
    Nat.le_trans time (work_degree _),Nat.le_trans sz (Nat.add_le_add_left (space_degree _) _)⟩

end JCA.GroupRun
