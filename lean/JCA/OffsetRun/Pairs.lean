import JCA.OffsetRun.Counting
import JCA.Direct.Size

namespace JCA.OffsetRun.Packing
open Offsets Counting
variable {n : Nat} (w : Labels n)

def range (n : Nat) := List.ofFn (fun i : Fin n => i)

theorem distinct (n : Nat) : (range n).Nodup := Constants.nodup_ofFn fun _ _ h => h

def left (a : Fin n) : Port n := ⟨a.val,by unfold count; omega⟩
def right (a : Fin n) : Port n := ⟨n+a.val,by unfold count; omega⟩

theorem left_right (a b : Fin n) : left a ≠ right b := by
  intro eq
  have h := congrArg Fin.val eq
  simp only [left,right] at h
  omega

theorem left_inj (a b : Fin n) (eq : left a = left b) : a = b := by
  have e := congrArg Fin.val eq
  exact Fin.ext e
theorem right_inj (a b : Fin n) (eq : right a = right b) : a = b :=
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))

theorem port_list (n : Nat) : ((range n).map left ++ (range n).map right).Nodup := by
  refine List.pairwise_append.mpr ⟨map_nodup (distinct _) left_inj,
    map_nodup (distinct _) right_inj,?_⟩
  intro x hx y hy
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
  exact left_right _ _

/-- Only one orientation of each pair occurs. The distance is always
    positive and each endpoint occurs in exactly n selected pairs. -/
def gap (i a b : Fin n) := w i (left a) - w i (right b) + (w i (right b) - w i (left a))

theorem gap_inj (fresh : Offsets.Fresh w) {i x a b c d : Fin n}
    (eq : gap w i a b = gap w x c d) : i = x ∧ a = c ∧ b = d := by
  unfold gap at eq
  have either : w i (left a) + w x (right d) = w i (right b) + w x (left c) ∨
      w i (left a) + w x (left c) = w i (right b) + w x (right d) := by omega
  rcases either with h|h
  · obtain ⟨g,l,r⟩ := fresh.pair (left_right a b) h
    exact ⟨g,left_inj _ _ l,right_inj _ _ r⟩
  · exact (left_right a d (fresh.pair (left_right a b) h).2.1).elim

def row (i : Fin n) := (range n).flatMap fun a => (range n).map (gap w i a)
def gaps := (range n).flatMap (row w)

theorem gaps_length : (gaps w).length = n^3 := by
  have len : (range n).length = n := List.length_ofFn
  have inner (i : Fin n) : (row w i).length = n*n := by
    rw [row,Direct.flat_length _ _ (k := n) (fun _ => (List.length_map _).trans len),len]
  rw [gaps,Direct.flat_length _ _ inner,len,Nat.pow_succ,Nat.pow_two,Nat.mul_assoc]

theorem gaps_distinct (fresh : Offsets.Fresh w) : (gaps w).Nodup := by
  apply flat_nodup (distinct n)
  · intro i
    apply flat_nodup (distinct n)
    · intro a
      exact map_nodup (distinct n) (fun b d eq => (gap_inj w fresh eq).2.2)
    · intro a b z u v
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp u
      obtain ⟨r,_,h⟩ := List.mem_map.mp v
      exact (gap_inj w fresh h.symm).2.1
  · intro i x z u v
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp u
    obtain ⟨c,_,k⟩ := List.mem_flatMap.mp v
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨d,_,eq⟩ := List.mem_map.mp k
    exact (gap_inj w fresh eq.symm).1

theorem gaps_positive (fresh : Offsets.Fresh w) (z : Nat) (h : z ∈ gaps w) : 0 < z := by
  obtain ⟨i,_,u⟩ := List.mem_flatMap.mp h
  obtain ⟨a,_,m⟩ := List.mem_flatMap.mp u
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp m
  have ne : w i (left a) ≠ w i (right b) := fun eq => left_right a b (fresh.single _ eq)
  unfold gap
  omega

end JCA.OffsetRun.Packing
