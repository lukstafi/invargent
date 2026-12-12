import JCA.GroupRun.Counts
import JCA.GroupRun.Unfold

namespace JCA.GroupRun
open Groups
open Words (Signature Letter System)

variable {S : Type} {rank : S → Nat} {n m : Nat} (s : Signature rank) (b : Letter rank)

/-- The jth tag adds at least j symbols. -/
private theorem block_lower (i : Fin n) :
    (width i)^2 ≤ 2 * mass ((LowerRun.indices (width i)).map (tag s b i)) := by
  suffices ∀ k h, k^2 ≤ 2 * mass ((LowerRun.descend (width i) k h).map (tag s b i))
    from this _ _
  intro k
  induction k with
  | zero => intro; simp
  | succ k ih =>
    intro h
    have prev := ih (Nat.le_of_succ_le h)
    rw [LowerRun.descend,List.map_cons,mass_cons,Nat.pow_two,Nat.succ_mul,Nat.mul_succ]
    rw [Nat.pow_two] at prev
    simp [tag,fee,var,Colouring.size,label,Tandem.Growth.nodes,Words.base_size]
    omega

private theorem cube_step (j : Nat) : (j+1)^3 ≤ j^3 + 3*(j+1)^2 := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_succ,Nat.succ_mul,Nat.add_mul]
  omega

/-- The first j groups contribute at least n²j³/6 cells.
    Using all n groups makes the fifth power unavoidable here. -/
theorem tags_lower (n : Nat) : n^5 ≤ 6*mass (tags s b n) := by
  let block := fun i : Fin n => (LowerRun.indices (width i)).map (tag s b i)
  rw [← lift_mass,tags_eq,show 5 = 2+3 by rfl,Nat.pow_add]
  suffices ∀ j h, n^2*j^3 ≤ 6*mass ((LowerRun.descend n j h).flatMap block)
    from this n _
  intro j
  induction j with
  | zero => intro; simp
  | succ j ih =>
    intro h
    let i : Fin n := ⟨j,h⟩
    have wide : n*(j+1) ≤ width i := by
      simp only [Nat.mul_succ,width,i,Nat.add_mul]
      omega
    have next : n^2*(j+1)^2 ≤ 2*mass (block i) := by
      rw [← Nat.mul_pow]
      exact Nat.le_trans (Nat.pow_le_pow_left wide _) (block_lower s b i)
    have prev := ih (Nat.le_of_succ_le h)
    rw [LowerRun.descend,List.flatMap_cons,mass_append]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (cube_step j))
    rw [Nat.mul_add,Nat.mul_left_comm (n^2) 3]
    unfold i at next
    omega

theorem packet_lower (es : System (Letter rank) (Fin m)) :
    let p := (run s b es).result
    (Direct.cells es+1)^5 ≤ 6 * mass p.sample := by
  intro p
  have le : Direct.cells es + 1 ≤ p.n := by
    rw [show p.n = _ from group_count s b es]
    unfold Direct.cells
    omega
  apply Nat.le_trans (Nat.pow_le_pow_left le _)
  apply Nat.le_trans (tags_lower s b _)
  unfold p
  rw [(run s b es).correct]
  simp only [compile,convert,Groups.compile,Groups.build,pre,lift_mass,mass_append]
  omega

/-- A lower bound on the size of this explicit representation.
    It concerns this construction only. -/
theorem output_lower (mono : Monadic.Mono rank) (alphabet : List S)
    (es : System (Letter rank) (Fin m)) :
    (Direct.cells es+1)^5 ≤ 6 * (Flat.run mono s b es).result.size alphabet := by
  apply Nat.le_trans (packet_lower s b es)
  rw [(Flat.run mono s b es).correct,Flat.size_encode,packet_mass,(run s b es).correct]
  omega

theorem Flat.write_ticks (mono : Monadic.Mono rank) (p : Packet rank) :
    (Flat.write mono p).ticks =
      8*(mass p.meet + mass p.pins + mass p.grouped + mass p.agree + mass p.sample) + 11 := by
  simp only [Flat.write,Flat.page_ticks]
  omega

theorem ticks_lower (mono : Monadic.Mono rank) (es : System (Letter rank) (Fin m)) :
    (Direct.cells es+1)^5 ≤ (Flat.run mono s b es).ticks := by
  have h := packet_lower s b es
  simp only [Flat.run,Flat.write_ticks]
  omega

end JCA.GroupRun
