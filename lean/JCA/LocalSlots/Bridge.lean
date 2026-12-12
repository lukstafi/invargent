import JCA.LocalSlots.Forward

namespace JCA.LocalSlots.Packet
open Programs Pattern Branching

variable {S T X H B : Type} {r : S → Nat} {k : T → Nat}

variable (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

theorem before_iff {x : Entry r} {y : X} (e : x.1 = profile P y) (i : Bool) (t : P.Ty) :
    Matches ((load P).term (before i x)) t ↔ Matches (Before P P i y) t := by
  rw [before,e,old]
  cases i <;> exact matches_norm P.R _ _ _

theorem after_iff {x : Entry r} {y : X} (e : x.1 = profile P y) (i : Bool) (t : P.Ty) :
    Matches ((load P).term (after i x)) t ↔ Matches (After P P i y) t := by
  rw [after,e,old]
  cases i <;> exact matches_norm P.R _ _ _

theorem valid {q : X → P.Term Nat} (sep : Restricted.NoCross P)
    (ok : Restricted.Accept P q) : Valid (packet P q) := by
  have h := transport P P ok sep
  apply back P
  intro i
  constructor
  · obtain ⟨θ,f⟩ := (h i).1
    refine ⟨θ,fun x m => ?_⟩
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
    exact (before_iff P (x := entry P q y) rfl i _).mpr (f y)
  · intro θ m x mem
    have pre y := (before_iff P (x := entry P q y) rfl i _).mp
      (m _ (List.mem_map.mpr ⟨y,P.xs.complete _,rfl⟩))
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    exact (after_iff P (x := entry P q y) rfl i _).mpr ((h i).2 θ pre y)

attribute [local instance] Decision.termEq
variable [DecidableEq S] [DecidableEq X] {xs : Packet r}

theorem use (ok : Valid xs) (sep : Restricted.NoCross P) (hidden : Clear P)
    (h : applicable P xs = true) : Restricted.Accept P (assemble P xs) := by
  have works := forward xs _ (preserves P) ok
  apply accept P sep hidden
  intro i
  constructor
  · obtain ⟨θ,f⟩ := (works i).1
    refine ⟨θ,fun y => ?_⟩
    obtain ⟨m,e⟩ := taken P h y
    exact (before_iff P e i _).mp (f _ m)
  · intro θ k y
    obtain ⟨m,e⟩ := taken P h y
    apply (after_iff P e i _).mp
    apply (works i).2 θ _ _ m
    intro x mem
    obtain ⟨z,rfl,f⟩ := all_used P h x mem
    exact (before_iff P f i _).mpr (k z)

end JCA.LocalSlots.Packet
