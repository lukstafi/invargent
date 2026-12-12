import JCA.PairWords.Sample

namespace JCA.PairWords
open Words Wire
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank)
    (gs : Fin k → Gate A (Fin m)) (u : Group m k → Tree rank)

theorem basic (i t) : targets s b gs u (base k i) t = fixed s b (base k i) t := by
  simp [targets,desc,value]

theorem first (j : Fin k) :
    targets s b gs u (cell m j 0) 0 = next s.g (next s.g (u (cell m j 0))) := by
  simp [targets,desc]

theorem other (j : Fin k) {r} (hr : r ≠ 0) :
    targets s b gs u (cell m j r) 0 = special s b j.val := by
  simp [targets,desc,hr,value]

theorem secondTarget (j : Fin k) (r) : targets s b gs u (cell m j r) 1 =
    fixed s b (home gs j r) (cell m j r).val := by simp [targets,desc,value]

theorem beyond (j : Fin k) (r) {t : Nat} (ht : t ≠ 0) (ht' : t ≠ 1) :
    targets s b gs u (cell m j r) t = fixed s b (cell m j r) t := by
  simp [targets,desc,ht,ht',value]

theorem targetHead (j : Fin k) (r) :
    ∃ a, targets s b gs u (cell m j r) 0 = next s.g (next s.g a) := by
  by_cases h : r = 0
  · subst r; exact ⟨_,first ..⟩
  · rw [other _ _ _ _ _ h]
    exact special_shape ..

theorem targetBody (j : Fin k) (r) {t : Nat} (ht : t ≠ 0) :
    ∃ a, targets s b gs u (cell m j r) t = next s.g (next b a) := by
  by_cases h : t = 1
  · subst t; rw [secondTarget]; exact fixed_shape ..
  · rw [beyond _ _ _ _ _ _ ht h]; exact fixed_shape ..

variable (ne : s.g ≠ b)
include ne

theorem fixed_inj {i a : Group m k} {t l}
    (eq : fixed s b i t = fixed s b a l) : i = a ∧ t = l :=
  Key.link.inj (unique s b ne (u := []) (v := []) (x := Key.link i t) (y := Key.link a l) eq)

theorem apart (j : Fin k) (r) {t : Nat} (ht : t ≠ 0) :
    targets s b gs u (cell m j r) 0 ≠ targets s b gs u (cell m j r) t := by
  obtain ⟨a,e⟩ := targetHead s b gs u j r
  obtain ⟨z,l⟩ := targetBody s b gs u j r ht
  rw [e,l]
  exact fun h => ne (next_inj (next_inj h).2).1

theorem high_injective (i : Group m k) (t l : Nat)
    (eq : targets s b gs u i t = targets s b gs u i l) : t = l := by
  rcases cases_group i with ⟨x,rfl⟩|⟨j,r,rfl⟩
  · rw [basic,basic] at eq; exact (fixed_inj s b ne eq).2
  by_cases ht : t = 0
  · subst t; exact Classical.byContradiction fun h => apart s b gs u ne j r (Ne.symm h) eq
  by_cases hl : l = 0
  · subst l; exact (apart s b gs u ne j r ht eq.symm).elim
  have diff : home gs j r ≠ cell m j r := outside (source (gs j) r) j r
  by_cases a : t = 1 <;> by_cases c : l = 1
  · omega
  · rw [a,secondTarget,beyond _ _ _ _ _ _ hl c] at eq
    exact (diff (fixed_inj s b ne eq).1).elim
  · rw [c,secondTarget,beyond _ _ _ _ _ _ ht a] at eq
    exact (diff (fixed_inj s b ne eq.symm).1).elim
  · rw [beyond _ _ _ _ _ _ hl c,beyond _ _ _ _ _ _ ht a] at eq
    exact (fixed_inj s b ne eq).2

theorem high_markers {v : Wire (extent m k) → Tree rank}
    (marks : ∀ i j, v (h i j) = targets s b gs u i j.val) : High s v := by
  constructor
  · intro i t
    rw [marks]
    rcases cases_group i with ⟨x,rfl⟩|⟨j,r,rfl⟩
    · rw [basic]; exact ⟨_,rfl⟩
    by_cases h : t.val = 0
    · rw [h]
      obtain ⟨a,e⟩ := targetHead s b gs u j r
      exact ⟨_,e⟩
    · obtain ⟨a,e⟩ := targetBody s b gs u j r h
      exact ⟨_,e⟩
  · intro i t l eq
    rw [marks,marks] at eq
    exact Fin.ext (high_injective s b gs _ ne _ _ _ eq)

theorem high (f : A → Nat) {v} (ok : Holds (sample s b f gs) v) : High s v :=
  high_markers s b gs _ ne ((sample_iff ..).mp ok).atH

end JCA.PairWords
