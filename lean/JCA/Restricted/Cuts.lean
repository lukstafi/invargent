import JCA.Restricted.Overlay

namespace JCA.Restricted.Cut
open Pattern Maximal

variable {S H B : Type} {r : S → Nat} {n : Nat}

theorem smaller {q : Pattern r H} {p : Pattern r B} (h : Cut q p) :
    leaves q ≤ leaves p := by
  induction h with
  | leaf => exact positive _
  | node s _ ih =>
    rw [leaves,leaves]
    apply Nat.max_le.mpr
    exact ⟨Nat.le_max_left .., Nat.le_trans
      (Thesis.Tuples.sum_mono fun i _ => ih i) (Nat.le_max_right ..)⟩

theorem lower {q : Pattern r H} {p : Pattern r B} (h : Cut q p) :
    Decision.height q ≤ Decision.height p := by
  induction h with
  | leaf =>
    rename_i x p
    cases p <;> simp [Decision.height]
  | node s _ ih =>
    rw [Decision.height,Decision.height,Nat.succ_le_succ_iff]
    apply max_le
    intro v m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact Nat.le_trans (ih i) (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem mem {q : Pattern r H} {p : Pattern r B} (h : Cut q p)
    (tag : H → Nat) {k : Nat} (bound : ∀ y, occurs y q → tag y < k) :
    q.sub (fun x => hole (tag x)) ∈ cuts k p := by
  induction h with
  | leaf x p =>
    have hit : (hole (tag x) : Pattern r Nat) ∈ (List.range k).map hole :=
      List.mem_map.mpr ⟨_,List.mem_range.mpr (bound x rfl),rfl⟩
    cases p with
    | hole => exact hit
    | node => exact List.mem_append_left _ hit
  | node s _ ih =>
    rw [cuts,sub]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨_,
      (Decision.mem_tuples ..).mpr (fun i => ih i (fun x m => bound x ⟨i,m⟩)),rfl⟩)

theorem enumeration (base : Tree r) (Q : Tuple r n H) (mask : Tuple r n B)
    (cut : ∀ j, Cut (Q j) (mask j)) :
    ∃ R ∈ prunings mask, inst R = inst Q := by
  obtain ⟨tag,bound,eq⟩ := numbered base Q
  have le : width Q ≤ width mask := Thesis.Tuples.sum_mono fun j _ => smaller (cut j)
  refine ⟨_,(Decision.mem_tuples ..).mpr ?_,eq⟩
  exact fun j => (cut j).mem _ (fun x occ =>
    Nat.lt_of_lt_of_le (bound j x occ) (Nat.le_trans (holes_bound Q) le))

end JCA.Restricted.Cut
