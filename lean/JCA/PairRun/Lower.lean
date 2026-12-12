import JCA.PairRun.Counts
import JCA.PairRun.Flat
import JCA.PairRun.Listed

namespace JCA.PairRun
open PairWords
open Groups (ports width Port)
open Words (Letter Signature Gate System)
open GroupRun (portCount port_count mass mass_cons mass_append fee)
variable {S A : Type} {rank : S → Nat} {n m k : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (d : Nat) (le : ∀ a, f a ≤ d) (lookup : Lookup f d)

theorem pins_lower (n : Nat) : 4*portCount n ≤ (pinsRun s b n).ticks := by
  simp only [pinsRun,DAG.Work.change]
  apply GroupRun.Loop.flat_min _ _ _ (fun i => width i + 1)
  intro i t
  simp only [pinRun]
  exact Nat.le_trans (GroupRun.Loop.map_min ..) (Nat.le_add_left ..)

private theorem cubic (n : Nat) : n^3 ≤ 4*portCount n := by
  have h : n*n*n ≤ (n+2)*n*(n+1) := Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) (Nat.le_add_right ..)
  rw [← port_count] at h
  rw [Nat.pow_succ,Nat.pow_two]
  omega

private theorem render_lower (gs : Array (Gate A (Fin m))) :
    let r := render s b f d le lookup gs
    r.result.n^3 ≤ r.ticks := by
  have := Nat.le_trans (cubic (extent m gs.size)) (pins_lower s b _)
  simp only [render]
  omega

/-- The shared emitter visits every port of the first conclusion. -/
theorem shared_lower (es : System A (Fin m)) :
    (Direct.cells es+1)^3 ≤ (run s b f d le lookup es).ticks := by
  let r := run s b f d le lookup es
  have h : Direct.cells es+1 ≤ r.result.n := by
    rw [r.correct]; exact (groups_bounds s b f es).1
  apply Nat.le_trans (Nat.pow_le_pow_left h _)
  simp only [r,run,buildRun]
  exact Nat.le_trans (render_lower s b f d le lookup _)
    (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..)))

variable (gs : Fin k → Gate A (Fin m))

theorem fee_lower (i : Group m k) (j : Port i) :
    j.val+1 ≤ fee (marker s b gs i j) := by
  by_cases h : 2 ≤ j.val
  · simp only [fee,marker,long gs i j.val h,value]
    simp [Colouring.size,fixed_nodes]
    omega
  · have := Nat.zero_le (Colouring.size (marker s b gs i j).rhs)
    change j.val+1 ≤ 1 + 1 + Colouring.size (marker s b gs i j).rhs
    omega

private theorem block_lower (i : Group m k) :
    (width i+1)^2 ≤ 2*mass ((LowerRun.indices (width i+1)).map (marker s b gs i)) := by
  suffices ∀ u h, u^2 ≤ 2*mass ((LowerRun.descend (width i+1) u h).map (marker s b gs i))
    from this _ _
  intro u
  induction u with
  | zero => intro; simp
  | succ u ih =>
    intro h
    have prev := ih (Nat.le_of_succ_le h)
    have next : u+1 ≤ fee (marker s b gs i ⟨u,h⟩) := fee_lower s b gs i ⟨u,h⟩
    rw [LowerRun.descend,List.map_cons,mass_cons,Nat.pow_two,Nat.succ_mul,Nat.mul_succ]
    rw [Nat.pow_two] at prev
    omega

private theorem cube_step (j : Nat) : (j+1)^3 ≤ j^3 + 3*(j+1)^2 := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_succ,Nat.succ_mul,Nat.add_mul]
  omega

/-- In the explicit output, the jth ordinary marker alone has at least
    j letters. The two exceptional ports also meet the fee bound. -/
theorem markers_lower : (extent m k)^5 ≤ 6*mass (ports (marker s b gs)) := by
  let n := extent m k
  let block := fun i : Fin n => (LowerRun.indices (width i+1)).map (marker s b gs i)
  rw [show 5 = 2+3 by rfl,Nat.pow_add]
  suffices ∀ j h, n^2*j^3 ≤ 6*mass ((LowerRun.descend n j h).flatMap block) from this n _
  intro j
  induction j with
  | zero => intro; simp
  | succ j ih =>
    intro h
    let i : Fin n := ⟨j,h⟩
    have wide : n*(j+1) ≤ width i+1 := by
      simp only [Nat.mul_succ,width,i,Nat.add_mul]
      omega
    have next : n^2*(j+1)^2 ≤ 2*mass (block i) := by
      rw [← Nat.mul_pow]
      exact Nat.le_trans (Nat.pow_le_pow_left wide _) (block_lower s b gs i)
    have prev := ih (Nat.le_of_succ_le h)
    rw [LowerRun.descend,List.flatMap_cons,mass_append]
    apply Nat.le_trans (Nat.mul_le_mul_left _ (cube_step j))
    rw [Nat.mul_add,Nat.mul_left_comm (n^2) 3]
    unfold i at next
    omega

theorem sample_lower (es : System A (Fin m)) :
    (Direct.cells es+1)^5 ≤ 6*mass (compile s b f es).sample := by
  apply Nat.le_trans (Nat.pow_le_pow_left (groups_bounds s b f es).1 _)
  unfold compile build
  rw [mass_indexed,sample,mass_append]
  exact Nat.le_trans (markers_lower s b _) (Nat.mul_le_mul_left 6 (Nat.le_add_right ..))

variable (mono : Monadic.Mono rank)

theorem output_lower (alphabet : List S) (es : System A (Fin m)) :
    (Direct.cells es+1)^5 ≤ 6*(Flat.run mono s b f d le lookup es).result.size alphabet := by
  have := sample_lower s b f es
  rw [(Flat.run mono s b f d le lookup es).correct,Flat.size_encode,packet_mass]
  omega

theorem ticks_lower (es : System A (Fin m)) :
    (Direct.cells es+1)^5 ≤ (Flat.run mono s b f d le lookup es).ticks := by
  have h := sample_lower s b f es
  simp only [Flat.run,Flat.write_ticks]
  rw [← (run s b f d le lookup es).correct] at h
  omega

theorem listed_lower {X : Type} [DecidableEq X] (alphabet : List X) (name : A → X)
    (es : System A (Fin m)) :
    (Direct.cells es+1)^3 ≤ (Listed.run alphabet name s b es).ticks := by
  simp only [Listed.run]
  exact Nat.le_trans (shared_lower s b _ _ _ _ _) (Nat.le_add_right ..)

end JCA.PairRun
