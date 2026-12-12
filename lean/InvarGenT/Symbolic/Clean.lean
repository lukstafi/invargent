import InvarGenT.Symbolic.Simplify

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

def both : Form L → Form L → Form L
  | .top, q => q
  | p, .top => p
  | p, q => .and p q

theorem both_iff (w : L.World) (ρ : Values L) (p q : Form L) :
    Holds w ρ (both p q) ↔ Holds w ρ p ∧ Holds w ρ q := by
  unfold both
  split <;> simp

theorem write_nil (ρ τ : Values L) : write [] ρ τ = ρ := by funext; simp [write]

namespace SortModel
variable {M : SortModel}

def simple : Test M → Form M.language
  | .eq l r => if l = r then .top else .atom (Test.eq l r)
  | .le l r => if l = r then .top else .atom (Test.le l r)

theorem simple_iff (w : M.World) (ρ : Values M.language) (a : Test M) :
    Holds w ρ (simple a) ↔ a.holds w ρ := by
  cases a with
  | eq l r | le l r =>
    rw [simple]
    split
    · subst r
      simp [Test.holds,M.refl]
    · rfl

def clean : Form M.language → Form M.language
  | .top => .top
  | .atom a => simple a
  | .and p q => both (clean p) (clean q)
  | .imp ps p => if ps.isEmpty then clean p else .imp ps (clean p)
  | .all xs p => if xs.isEmpty then clean p else .all xs (clean p)
  | .ex xs p => if xs.isEmpty then clean p else .ex xs (clean p)
  | .satEx xs p =>
    match clean p with
    | .top => .top
    | q => .satEx xs q

theorem clean_iff (p : Form M.language) (w : M.World) (ρ : Values M.language) :
    Holds w ρ (clean p) ↔ Holds w ρ p := by
  induction p generalizing w ρ with
  | top => rfl
  | atom a => exact simple_iff w ρ a
  | and p q ih jh => exact (both_iff ..).trans (and_congr (ih w ρ) (jh w ρ))
  | imp ps p ih => cases ps <;> simp [clean,ih,atoms]
  | all xs p ih =>
    cases xs with
    | cons => simp [clean,ih]
    | nil =>
      simp [clean,ih,write_nil]
      exact ⟨fun h _ => h,fun h => h ρ⟩
  | ex xs p ih =>
    cases xs with
    | cons => simp [clean,ih]
    | nil =>
      simp [clean,ih,write_nil]
      exact ⟨fun h => ⟨ρ,h⟩,fun h => h.choose_spec⟩
  | satEx xs p ih =>
    have eq : Holds w ρ (.satEx xs (clean p)) ↔ Holds w ρ (.satEx xs p) :=
      exists_congr fun v => exists_congr fun _ => ih v _
    rw [clean,← eq]
    split
    · rename_i h
      rw [h]; exact iff_of_true trivial ⟨w,ρ,trivial⟩
    · rfl

end SortModel
end InvarGenT.Symbolic
