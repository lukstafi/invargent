import JCA.LocalSlots.Support

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

namespace Pins

variable (A : Pins r n)

def examplePacket :=
  packet (A.program n) (numbered (A.program n).xs (A.scheme n (Nat.le_refl _)))

theorem example_valid : Packet.Valid A.examplePacket :=
  Packet.valid _ (A.apart n) (number_accept _ (A.sufficient n (Nat.le_refl _)))

attribute [local instance] Decision.termEq
variable [DecidableEq S] (m : Nat)

theorem example_fits (pos : 0 < n) (le : n ≤ m) :
    applicable (A.program m) A.examplePacket = true := by
  apply (applicable_iff _ _ _).mpr
  intro i
  change More (number (A.program n) i) (number (A.program m) i)
  rw [counts,counts]
  split <;> unfold More <;> omega

/-- The one accepted example with exactly n donors answers every
    query in this family, including negative queries. -/
theorem exact_example (pos : 0 < n) (diff : A.Distinct) (syms : Roster S) :
    Machine.run [A.examplePacket] (A.program m) = true ↔ n ≤ m := by
  constructor
  · intro h
    have valid : ∀ xs ∈ [A.examplePacket], Packet.Valid xs := by
      intro xs mem
      rw [List.mem_singleton.mp mem]
      exact A.example_valid
    exact (A.raw m diff syms).mp (Learn.run_sound _ valid (A.apart m) syms h)
  · intro le
    exact (Machine.agrees ..).mpr ((present _).mpr
      ⟨A.clear m,_,.head _,A.example_fits m pos le⟩)

end Pins

namespace Learn

attribute [local instance] Decision.termEq
variable [DecidableEq S]

/-- A valid one-slot certificate with one bare parameter proves
    convergence at stage two for a single profile. -/
theorem one (syms : Roster S) (i : Profile r)
    (ok : Packet.Valid [(i,hole 0)]) : Ready [i] (stage syms [i] 2) := by
  refine ⟨fun _ mem => (invariant syms _ mem).1,?_⟩
  intro xs good
  cases xs with
  | nil => exact learned syms _ good (Nat.zero_le _)
  | cons x xs =>
    have over : Over [i] [(i,hole 0)] := by simp [Over]
    obtain ⟨ys,m,rel⟩ := learned syms _ (n := 1) ⟨ok,over⟩ (Nat.le_refl _)
    refine ⟨ys,m,trans rel (fun j => ?_)⟩
    have eq := List.mem_singleton.mp (good.2 x (.head _))
    by_cases h : j = i
    · subst j
      simp [More,count,fiber,eq]
    · have missing : j ∉ (x::xs).map Prod.fst := by
        intro m
        obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
        exact h (List.mem_singleton.mp (good.2 z mz))
      rw [(LocalSlots.missing ..).mpr missing]
      simp [More,count,fiber,Ne.symm h]

end Learn
end JCA.LocalSlots
