import JCA.LocalSlots.Compression
import JCA.LocalSlots.Counting

namespace JCA.LocalSlots.Compile
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {d : Nat}
    {ps : List (Profile r)} {words : List (Pattern (wire r) Nat)}
    {xs ys : Packet r}

def subsets : List X → List (List X)
  | [] => [[]]
  | x::l =>
      let tail := subsets l
      tail ++ tail.map (List.cons x)

theorem how_many (l : List X) : (subsets l).length = 2^l.length := by
  induction l with
  | nil => rfl
  | cons _ _ ih =>
    rw [subsets,List.length_append,List.length_map,ih,List.length_cons,Nat.pow_succ]
    omega

theorem sublist {l l' : List X} (h : l' ∈ subsets l) : l'.Sublist l := by
  induction l generalizing l' with
  | nil =>
    cases List.mem_singleton.mp h
    exact .slnil
  | cons x l ih =>
    rcases List.mem_append.mp h with m|m
    · exact .cons _ (ih m)
    · obtain ⟨_,k,rfl⟩ := List.mem_map.mp m
      exact .cons₂ _ (ih k)

theorem filtered (l : List X) (f : X → Bool) : l.filter f ∈ subsets l := by
  induction l with
  | nil => exact .head _
  | cons x l ih =>
    rw [List.filter_cons,subsets]
    split
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact List.mem_append_left _ ih

theorem same_valid (h : ∀ x, x ∈ xs ↔ x ∈ ys) (ok : Packet.Valid xs) : Packet.Valid ys := by
  simp only [Packet.Valid,Packet.Pass,← h]
  exact ok

attribute [local instance] Decision.termEq
variable [DecidableEq S]

theorem below (h : ∀ x, x ∈ xs ↔ x ∈ ys) (nd : ys.Nodup) : Learn.BelowPacket ys xs := by
  intro i
  constructor
  · apply Thesis.Tuples.length_bound (nd.sublist List.filter_sublist)
    intro x m
    obtain ⟨mem,e⟩ := member.mp m
    exact member.mpr ⟨(h _).mpr mem,e⟩
  · simp only [missing,List.mem_map,h,imp_self]

def grid (ps : List (Profile r)) (words : List (Pattern (wire r) Nat)) :=
  ps.flatMap fun i => words.map (Prod.mk i)

def table (ps : List (Profile r)) (words : List (Pattern (wire r) Nat)) :=
  (subsets (Fixed.dedup (grid ps words))).filter (fun xs => Packet.check xs)

theorem size : (table ps words).length ≤ 2^(ps.length * words.length) := by
  apply Nat.le_trans (List.length_filter_le ..)
  rw [how_many]
  apply Nat.pow_le_pow_right (by decide)
  have len : (grid ps words).length = ps.length * words.length :=
    Size.flat _ _ _ fun _ => List.length_map _
  rw [← len]
  exact Thesis.Tuples.length_bound (Fixed.dedup_unique _) fun _ => (Fixed.dedup_mem ..).mp

theorem sound (mem : xs ∈ table ps words) : Packet.Valid xs :=
  (Packet.check_iff xs).mp (List.mem_filter.mp mem).2

theorem grid_member (mem : xs ∈ table ps words) (h : x ∈ xs) :
    x.1 ∈ ps ∧ x.2 ∈ words := by
  have m := (Fixed.dedup_mem ..).mp ((sublist (List.mem_filter.mp mem).1).subset h)
  obtain ⟨_,hi,k⟩ := List.mem_flatMap.mp m
  obtain ⟨_,hw,rfl⟩ := List.mem_map.mp k
  exact ⟨hi,hw⟩

/-- Delete duplicate entries, then arrange the remaining ones in
    grid order. Neither change affects packet validity. -/
theorem covers (h : ∀ x ∈ xs, x.1 ∈ ps ∧ x.2 ∈ words)
    (ok : Packet.Valid xs) : Learn.Covers (table ps words) xs := by
  let all := Fixed.dedup (grid ps words)
  let ys := all.filter (fun x => decide (x ∈ xs))
  have same (x) : x ∈ xs ↔ x ∈ ys := by
    unfold ys
    rw [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun m => ⟨(Fixed.dedup_mem ..).mpr (List.mem_flatMap.mpr
      ⟨_,(h _ m).1,List.mem_map.mpr ⟨_,(h _ m).2,rfl⟩⟩),m⟩,And.right⟩
  exact ⟨ys,List.mem_filter.mpr ⟨filtered _ _,(Packet.check_iff _).mpr (same_valid same ok)⟩,
    below same ((Fixed.dedup_unique _).sublist List.filter_sublist)⟩

end JCA.LocalSlots.Compile
