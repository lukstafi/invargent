import JCA.LocalSlots.Cost

namespace JCA.LocalSlots
open Programs Pattern

variable {S X Y : Type} {r : S → Nat} {d : Nat} [DecidableEq S]
attribute [local instance] Decision.termEq

namespace Compile

theorem per_profile {ps : List (Profile r)} {ws : List (Pattern (wire r) Nat)}
    {xs : Packet r} (m : xs ∈ table ps ws) (i : Profile r) :
    count xs Prod.fst i ≤ ws.length := by
  have nd : xs.Nodup :=
    (Fixed.dedup_unique _).sublist (sublist (List.mem_filter.mp m).1)
  have list : (fiber xs Prod.fst i).Nodup := nd.sublist List.filter_sublist
  have le : count xs Prod.fst i ≤ (ws.map (Prod.mk i)).length := by
    apply Thesis.Tuples.length_bound list
    intro x mx
    obtain ⟨h,e⟩ := member.mp mx
    exact List.mem_map.mpr ⟨_,(grid_member m h).2,e ▸ rfl⟩
  rwa [List.length_map] at le

theorem test {ps : List (Profile r)} {ws : List (Pattern (wire r) Nat)}
    {xs : Packet r} (m : xs ∈ table ps ws) (P : Program r X)
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)] :
    applicable P xs = true ↔ ∀ i,
      More (count xs Prod.fst i) (clipped P (max 1 ws.length) i) := by
  rw [applicable,fits_iff,Below]
  exact forall_congr' fun i => clip_more (Nat.le_max_left ..)
    (Nat.le_trans (per_profile m i) (Nat.le_max_right ..))

end Compile

namespace Linear

def Threshold (r : S → Nat) (d k : Nat) :=
  ∀ {X Y : Type} (P : Program r X) [∀ i, DecidableEq (P.β i)]
    [∀ i, DecidableEq (P.γ i)] (M : Program r Y) [∀ i, DecidableEq (M.β i)]
    [∀ i, DecidableEq (M.γ i)],
    Restricted.Independent P → Restricted.Bounded P d → Clear P →
    Restricted.Independent M → Restricted.Bounded M d → Clear M →
    (∀ i, clipped P k i = clipped M k i) →
    (HasPrefixAnswer P.univ P.premise P.conclusion ↔
      HasPrefixAnswer M.univ M.premise M.conclusion)

theorem threshold (r : S → Nat) (syms : Roster S) (d : Nat) :
    Threshold r d (max 1 (words r syms d).length) := by
  intro X Y P db dg M eb eg sep ht clearP apart small clearM eq
  rw [← Compile.exact_linear P syms sep ht (finite r syms d P ht),
    ← Compile.exact_linear M syms apart small (finite r syms d M small),
    Machine.agrees,Machine.agrees,present,present,and_iff_right clearP,and_iff_right clearM]
  refine exists_congr fun xs => and_congr_right fun mem => ?_
  rw [Compile.test mem,Compile.test mem,funext eq]

theorem threshold_lower {k n : Nat} (A : Pins r n) (diff : A.Distinct) (syms : Roster S)
    (pos : 0 < d) (depth : ∀ j, (A.target j).depth ≤ d) (t : Threshold r d k) :
    n ≤ k := by
  apply Nat.le_of_not_lt
  intro lt
  have eq := t (A.program n) (A.program k)
    (A.independent n) (A.bounded n pos depth) (A.clear n)
    (A.independent k) (A.bounded k pos depth) (A.clear k)
    (A.same n (Nat.le_of_lt lt) (Nat.le_refl _))
  rw [A.raw n diff syms,A.raw k diff syms] at eq
  exact Nat.not_le_of_lt lt (eq.mp (Nat.le_refl _))

omit [DecidableEq S] in
theorem binary (d : Nat) :
    ∃ k, Threshold (Colours.rank 2 2) (d+2) k ∧ k ≤ Size.shapes 2 3 (d+2) ∧
    ∀ j, Threshold (Colours.rank 2 2) (d+2) j → 2^(2^(d+1)) ≤ j := by
  have h := @threshold _ _ (Colours.rank 2 2) (Colours.alphabet 2) (d+2)
  exact ⟨_,h,Nat.max_le.mpr ⟨Size.positive ..,
    Size.shape_bound (Colours.alphabet 2) (r := Colours.rank 2 2) (p := 2)
      (by rintro (_|_) <;> simp [Colours.rank])⟩,
    fun _ t => threshold_lower (Colours.pins (Nat.succ_pos 1) 2 d)
      (Colours.distinct _ _ _) (Colours.alphabet 2) (Nat.zero_lt_succ _)
      (fun _ => Colours.depth _ _) t⟩

end Linear
end JCA.LocalSlots
