import JCA.BitPins.Reduction

namespace JCA.BitPins.Emit
open Partition (Instance Slot row names nd_map names_nd index_at mem_row)
variable {n : Nat}

abbrev Edge := Nat × Nat

def star (base n : Nat) :=
  (List.range n).map fun j => (base,base+j+1)

def blocks (base : Nat) : List Nat → List Edge
  | [] => []
  | w::ws => star base w ++ blocks (base+w+1) ws

theorem range_map {α : Type} (f : Nat → α) (n : Nat) :
    (List.range n).map f = (names n).map (fun i => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    simp only [names,List.getElem_map,List.getElem_range,List.getElem_ofFn,id_eq]

variable (w : Fin n → Nat)
abbrev padded (i : Fin n) := w i + 1

def slots (xs : List (Fin n)) := xs.flatMap (row (padded w))

def ends (xs : List (Fin n)) (base : Nat) (t : Slot w) : Edge :=
  (base+(slots w xs).idxOf ⟨t.row,0⟩,base+(slots w xs).idxOf ⟨t.row,t.pos.succ⟩)

private theorem at_row (x : Fin n) (j : Fin (padded w x)) :
    (row (padded w) x).idxOf ⟨x,j⟩ = j.val := by
  have nd : (row (padded w) x).Nodup := nd_map (names_nd _)
    (by intro a b eq; cases eq; rfl)
  have lt : j.val < (row (padded w) x).length := by rw [Partition.row_size]; exact j.isLt
  have h := index_at nd _ lt
  simp only [row,names,List.getElem_map,List.getElem_ofFn,id_eq] at h
  exact h

private theorem head (base : Nat) (x : Fin n) (xs : List (Fin n)) :
    (row w x).map (ends w (x::xs) base) = star base (w x) := by
  rw [star,range_map,row,List.map_map]
  apply List.map_congr_left
  intro i _
  simp [ends,slots,List.idxOf_append,at_row,Nat.add_assoc]

private theorem rest (base : Nat) (x : Fin n) (xs : List (Fin n)) (fresh : x ∉ xs) :
    (xs.flatMap (row w)).map (ends w (x::xs) base) =
      (xs.flatMap (row w)).map (ends w xs (base+w x+1)) := by
  apply List.map_congr_left
  intro t ht
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp ht
  have ne : t.row ≠ x := fun eq => fresh ((eq.symm.trans ((mem_row t i).mp m)) ▸ hi)
  simp only [ends,slots,List.flatMap_cons,List.idxOf_append,mem_row,if_neg ne,Partition.row_size,padded]
  congr 1 <;> omega

/-- Every slot number is recovered by an offset calculation. No
    search in the dependent list of slots is needed to emit an edge. -/
theorem blocks_eq (base : Nat) (xs : List (Fin n)) (nd : xs.Nodup) :
    blocks base (xs.map w) = (xs.flatMap (row w)).map (ends w xs base) := by
  induction xs generalizing base with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,blocks,List.flatMap_cons,List.map_append,head,rest _ _ _ _ miss,ih _ tail]

end JCA.BitPins.Emit
