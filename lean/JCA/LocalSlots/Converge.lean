import JCA.LocalSlots.Train

namespace JCA.LocalSlots.Learn
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {ps : List (Profile r)}
    {xs ys : Packet r} {table : List (Packet r)} {m n : Nat}

attribute [local instance] Decision.termEq
variable [DecidableEq S]

abbrev Sample (ps : List (Profile r)) := { xs : Packet r // Good ps xs }

theorem zero (s : Sample ps) (i : Profile r) (h : i ∉ ps) :
    count s.val Prod.fst i = 0 := by
  rw [missing]
  intro m
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  exact h (s.property.2 _ mx)

theorem sequence (f : Nat → Sample ps) :
    ∃ a b, a < b ∧ BelowPacket (f a).val (f b).val := by
  obtain ⟨g,up,h⟩ := Dickson.sequence ps (fun n => count (f n).val Prod.fst)
  refine ⟨g 0,g 1,up 0 1 (Nat.zero_lt_succ _),fun i => ?_⟩
  by_cases mem : i ∈ ps
  · exact h 0 1 (Nat.zero_lt_succ _) _ mem
  rw [More,zero _ i mem,zero _ i mem]
  exact ⟨Nat.le_refl _,id⟩

variable (syms : Roster S) (ps : List (Profile r))

theorem eventually : ∃ n, Ready ps (stage syms ps n) := by
  obtain ⟨samples,h⟩ := Dickson.basis (fun x y : Sample ps => BelowPacket x.val y.val) sequence
  let k := (samples.map (fun s => budget s.val)).foldr max 0
  refine ⟨k+1,fun _ m => (invariant syms ps m).1,?_⟩
  intro xs good
  obtain ⟨s,m,le⟩ := h ⟨xs,good⟩
  have bound : budget s.val ≤ k := le_max (List.mem_map.mpr ⟨_,m,rfl⟩)
  obtain ⟨ys,mem,rel⟩ := learned syms ps s.property bound
  exact ⟨ys,mem,trans rel le⟩

theorem stable (done : Ready ps (stage syms ps n)) (le : n ≤ m) :
    stage syms ps m = stage syms ps n := by
  induction le with
  | refl => rfl
  | step _ ih =>
    rw [stage,ih]
    exact no_change done (fun _ mem => ((candidates_iff syms).mp mem).1)

/-- The executable table stops changing after a finite stage common
    to every future query over this list of profiles. A run of equal
    consecutive tables alone does not certify that this has happened. -/
theorem converges : ∃ n, Ready ps (stage syms ps n) ∧
    ∀ m, n ≤ m → stage syms ps m = stage syms ps n := by
  obtain ⟨n,h⟩ := eventually syms ps
  exact ⟨n,h,fun _ => stable syms ps h⟩

end JCA.LocalSlots.Learn
