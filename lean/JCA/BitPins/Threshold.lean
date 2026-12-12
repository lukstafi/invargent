import JCA.BitPins.Profiles

namespace JCA.BitPins
open Partition (Instance slots_nd nd_map length_le_cover)
variable {S : Type} {rank : S → Nat} {k : Nat} {M : Markers rank} {R : Instance}
    {V : Paint rank R k} {xs : List (Tree rank)}

/-- Only input cells of the probes are read. -/
def Uses (R : Instance) (V : Paint rank R k) (xs : List (Tree rank)) :=
  ∀ i x, R.U x → V i x ∈ xs

theorem profile_bound (force : Forces M R V) (base : M.base ∈ xs) (use : Uses R V xs) :
    R.inputs.length < xs.length ^ k := by
  have sep := necessary force
  let low := fun _ : Fin k => M.base
  let col := fun h : R.Input => fun i => V i (R.input h)
  let vs := low :: R.inputs.map col
  have nd : vs.Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · intro hit
      obtain ⟨x,_,eq⟩ := List.mem_map.mp hit
      obtain ⟨i,ne⟩ := sep.active _ (R.universal x)
      exact ne (congrFun eq i)
    · exact nd_map (slots_nd _) fun x y eq => R.input_inj
        (sep.distinct _ _ (R.universal x) (R.universal y) (congrFun eq))
  have sub : ∀ v ∈ vs, v ∈ Profiles.vectors xs k := by
    intro v hv
    apply Profiles.inside.mpr
    intro i
    rcases List.mem_cons.mp hv with rfl | hit
    · exact base
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hit
      exact use i _ (R.universal x)
  have le := length_le_cover nd sub
  rw [Profiles.count,show vs.length = R.inputs.length + 1 by simp [vs]] at le
  exact le

private theorem assign (t : Tree rank) (R : Instance) {vs : List (Fin k → Tree rank)}
    (distinct : vs.Nodup) (size : R.inputs.length ≤ vs.length) :
    ∃ V : Paint rank R k, (∀ x, R.U x → (fun i => V i x) ∈ vs) ∧ Distinguishes R V := by
  let low := fun _ : Fin k => t
  let col := fun x : R.Var => if h : x.val < vs.length then vs[x.val] else low
  have here (x : R.Var) (hx : R.U x) : x.val < vs.length := Nat.lt_of_lt_of_le hx size
  have mem (x : R.Var) (hx : R.U x) : col x ∈ vs := by
    unfold col
    rw [dif_pos (here x hx)]
    exact List.getElem_mem _
  refine ⟨fun i x => col x i,mem,?_⟩
  · intro x y hx hy same
    have eq : col x = col y := funext same
    unfold col at eq
    rw [dif_pos (here x hx),dif_pos (here y hy)] at eq
    apply Fin.ext
    apply Classical.byContradiction
    intro ne
    have different := List.pairwise_iff_getElem.mp distinct
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · exact different _ _ _ _ lt eq
    · exact different _ _ _ _ gt eq.symm

theorem distinct_threshold (t : Tree rank) (R : Instance) (k : Nat) (nd : xs.Nodup) :
    (∃ V : Paint rank R k, Uses R V xs ∧ Distinguishes R V) ↔ R.inputs.length ≤ xs.length ^ k := by
  constructor
  · rintro ⟨V,u,diff⟩
    let col := fun h : R.Input => fun i => V i (R.input h)
    have unique : (R.inputs.map col).Nodup := nd_map (slots_nd _) fun x y eq => R.input_inj
      (diff _ _ (R.universal x) (R.universal y) (congrFun eq))
    have sub : ∀ v ∈ R.inputs.map col, v ∈ Profiles.vectors xs k := by
      intro v hv
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      exact Profiles.inside.mpr fun i => u i _ (R.universal x)
    simpa only [List.length_map,Profiles.count] using length_le_cover unique sub
  · intro le
    obtain ⟨V,h,d⟩ := assign t R (Profiles.distinct nd k) (by rwa [Profiles.count])
    exact ⟨V,fun i x hx => Profiles.inside.mp (h x hx) i,d⟩

/-- Reserve the all-base vector. Give the first n remaining vectors
    to the n inputs. The enumeration witnesses existence only. -/
theorem enough_profiles (M : Markers rank) (R : Instance) (nd : xs.Nodup)
    (base : M.base ∈ xs) (room : R.inputs.length < xs.length ^ k) :
    ∃ V : Paint rank R k, Uses R V xs ∧ Forces M R V := by
  classical
  let low := fun _ : Fin k => M.base
  let vs := (Profiles.vectors xs k).erase low
  have all := Profiles.distinct nd k
  have distinct : vs.Nodup := all.erase _
  have miss : low ∉ vs := all.not_mem_erase
  have size : R.inputs.length ≤ vs.length := by
    have hit : low ∈ Profiles.vectors xs k := Profiles.inside.mpr fun _ => base
    unfold vs
    rw [List.length_erase_of_mem hit,Profiles.count]
    omega
  obtain ⟨V,mem,d⟩ := assign M.base R distinct size
  refine ⟨V,?_,sufficient ⟨?_,d⟩⟩
  · intro i x hx
    exact Profiles.inside.mp (List.mem_of_mem_erase (mem x hx)) i
  · intro x hx
    apply Classical.byContradiction
    intro neg
    have eq : (fun i => V i x) = low := funext fun i => Classical.byContradiction fun ne => neg ⟨i,ne⟩
    exact miss (eq ▸ mem x hx)

theorem threshold (M : Markers rank) (R : Instance) (k : Nat) (nd : xs.Nodup)
    (base : M.base ∈ xs) :
    (∃ V : Paint rank R k, Uses R V xs ∧ Forces M R V) ↔ R.inputs.length < xs.length ^ k :=
  ⟨fun ⟨_,u,h⟩ => profile_bound h base u,enough_profiles M R nd base⟩

theorem bit_threshold (M : Markers rank) (R : Instance) (k : Nat) :
    (∃ V : Paint rank R k, Uses R V [M.base,M.pin true] ∧ Forces M R V) ↔
      depth R.inputs.length ≤ k := by
  rw [depth_iff]
  have nd : [M.base,M.pin true].Nodup :=
    List.nodup_cons.mpr ⟨fun h => M.distinct (List.mem_singleton.mp h),by simp⟩
  exact threshold M R k nd (.head _)

theorem bits_minimal (M : Markers rank) (R : Instance) :
    Uses R (bits M R) [M.base,M.pin true] ∧ Forces M R (bits M R) ∧
    ∀ k (V : Paint rank R k), Uses R V [M.base,M.pin true] → Forces M R V →
      depth R.inputs.length ≤ k := by
  refine ⟨?_,sufficient (bits_separate M R),fun k V h f => (bit_threshold M R k).mp ⟨V,h,f⟩⟩
  intro i x _
  rw [bits]
  cases bit R i x
  · exact .head _
  · exact .tail _ (.head _)

end JCA.BitPins
