import JCA.Arithmetic.Affine

namespace JCA.Arithmetic

variable {s N n : Nat} {E : Fin (s+1) → Fin (s+1) → Prop}
    {u v : Fin (s+1)} {start finish : Fin (s+1) → Prop}

def Drop (E : Fin (s+1) → Fin (s+1) → Prop) (i j : Fin s) := E i.succ j.succ

def Live (E : Fin (s+1) → Fin (s+1) → Prop) (finish : Fin (s+1) → Prop) (v : Fin (s+1)) :=
  ∃ k w, Walk E k v w ∧ finish w

/-- A vertex that starts active and loops can never reach the output
    if the graph misses a length at least s. A shortest path to the
    output would have length at most s, and the loop supplies the rest. -/
theorem dead_zero (initial : start 0) (loop : E 0 0) (large : s ≤ N)
    (absent : ¬ Accepted E start finish N) : ¬ Live E finish 0 := by
  rintro ⟨k,w,path,final⟩
  obtain ⟨m,short,_,quick⟩ := path.shorten (p := 1) (by decide)
  have wait := (Walk.single loop).pump (N-m)
  rw [Nat.one_mul] at wait
  have full := wait.append quick
  rw [Nat.sub_add_cancel (by omega)] at full
  exact absent ⟨0,w,initial,full,final⟩

theorem Walk.restrict (path : Walk E n u v) (live : Live E finish v)
    (zero : ¬ Live E finish 0) :
    ∃ i j : Fin s, u = i.succ ∧ v = j.succ ∧ Walk (Drop E) n i j := by
  induction n generalizing v with
  | zero =>
    obtain rfl := Walk.zero_iff.mp path
    obtain ⟨i,eq⟩ := Fin.eq_succ_of_ne_zero (show u ≠ 0 from fun h => zero (h ▸ live))
    exact ⟨i,i,eq,eq,Walk.nil _⟩
  | succ n ih =>
    obtain ⟨j,rfl⟩ := Fin.eq_succ_of_ne_zero (show v ≠ 0 from fun h => zero (h ▸ live))
    obtain ⟨w,pre,edge⟩ := Walk.snoc.mp path
    obtain ⟨k,t,suf,final⟩ := live
    have prev : Live E finish w := ⟨1+k,t,(Walk.single edge).append suf,final⟩
    obtain ⟨i,l,first,rfl,reduced⟩ := ih pre prev
    exact ⟨i,j,first,rfl,Walk.snoc.mpr ⟨l,reduced,edge⟩⟩

theorem accepted_drop (zero : ¬ Live E finish 0) :
    Accepted E start finish n ↔ Accepted (Drop E) (fun i => start i.succ)
      (fun j => finish j.succ) n := by
  constructor
  · rintro ⟨u,v,initial,path,final⟩
    obtain ⟨i,j,rfl,rfl,reduced⟩ := path.restrict ⟨0,v,Walk.nil _,final⟩ zero
    exact ⟨i,j,initial,reduced,final⟩
  · rintro ⟨i,j,initial,⟨a,l,r,steps⟩,final⟩
    exact ⟨i.succ,j.succ,initial,
      ⟨fun k => (a k).succ,congrArg Fin.succ l,congrArg Fin.succ r,steps⟩,final⟩

theorem last_gap_loop (initial : start 0) (loop : E 0 0) (hole : ¬ Accepted E start finish N)
    (later : ∀ n > N, Accepted E start finish n) : N < s*s := by
  by_cases large : s ≤ N
  · have zero := dead_zero initial loop large hole
    exact last_gap (fun a => hole ((accepted_drop zero).mpr a))
      (fun n lt => (accepted_drop zero).mp (later n lt))
  · have bound := Nat.mul_le_mul_left s (show 1 ≤ s by omega)
    rw [Nat.mul_one] at bound
    omega

namespace Affine

variable {A : Type} {L : Affine A s} {v : Vec A}

/-- The denominator is a positive self-loop, so only the s genuine
    inequality slacks count toward the last-gap bound. -/
theorem strict_lower (caller : L.Caller N v) : N < s*s := by
  have loop : L.Edge 0 0 := fun u good _ => (L.closed u good).2.1
  exact last_gap_loop (show L.Start v 0 from caller.1.2.1) loop
    (fun h => (caller.language N).mp h rfl)
    (fun n lt => (caller.language n).mpr (by omega))

theorem strict_lower_1024 (caller : L.Caller 1024 v) : 33 ≤ s := by
  have h := strict_lower caller
  apply Nat.le_of_not_gt
  intro small
  have := Nat.mul_le_mul (show s ≤ 32 by omega) (show s ≤ 32 by omega)
  omega

end Affine
end JCA.Arithmetic
