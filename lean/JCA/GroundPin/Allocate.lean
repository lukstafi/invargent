import JCA.GroundPin.Problem

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

open Partition.Instance
variable {R : Instance} {f : R.Item → R.Group}

theorem row_index (i : R.Item) (s : Fin (R.weight i)) :
    (row R.weight i).idxOf ⟨i,s⟩ = s.val := by
  have nd : (row R.weight i).Nodup := by
    apply nd_map (names_nd _)
    intro x y h
    cases h
    rfl
  have lt : s.val < (row R.weight i).length := by rw [row_size]; exact s.isLt
  have e : (row R.weight i)[s.val]'lt = ⟨i,s⟩ := by
    simp [row,names]
  have h := index_at nd _ lt
  rwa [e] at h

theorem contiguous (is : List R.Item) (i : R.Item) (h : i ∈ is) :
    ∃ b, ∀ k : Fin (R.weight i), (is.flatMap (row R.weight)).idxOf ⟨i,k⟩ = b + k.val := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    rw [List.flatMap_cons]
    by_cases eq : i = j
    · subst j
      refine ⟨0,fun k => ?_⟩
      rw [List.idxOf_append,if_pos ((mem_row (⟨i,k⟩ : R.Token) i).mpr rfl),row_index,Nat.zero_add]
    · obtain ⟨b,hit⟩ := ih ((List.mem_cons.mp h).resolve_left eq)
      refine ⟨b + R.weight j,fun k => ?_⟩
      rw [List.idxOf_append,if_neg (fun m => eq ((mem_row _ _).mp m)),hit,row_size]
      omega

variable (ok : R.Balanced f)

def slot (t : R.Token) : R.Step := ⟨f t.row,position ok t⟩
def firstToken (i : R.Item) : R.Token := ⟨i,⟨0,R.positive i⟩⟩
def first (i : R.Item) : R.Step := slot ok (firstToken i)
def amount (i : R.Item) := target R (first ok i)

theorem allocated (s : R.Step) : ∃ t, slot ok t = s := by
  obtain ⟨j,p⟩ := s
  obtain ⟨t,rfl,h⟩ := filled ok j p
  exact ⟨t,by rw [slot,h]⟩

theorem advance (t : R.Token) : mark R (slot ok t) = mark R (first ok t.row) + t.pos.val := by
  obtain ⟨i,k⟩ := t
  obtain ⟨b,atPos⟩ := contiguous (R.members f (f i)) i ((R.mem_members _ _ _).mpr rfl)
  rw [← R.bucket_rows] at atPos
  simp only [mark,slot,first,firstToken,position,atPos]
  omega

theorem height_account (t : R.Token) :
    amount ok t.row + mark R (slot ok t) = signal R t := by
  rw [advance]
  have := below R (first ok t.row)
  unfold signal amount target
  unfold mark at *
  omega

end JCA.GroundPin
