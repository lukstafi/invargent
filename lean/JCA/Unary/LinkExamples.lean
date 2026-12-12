import JCA.Unary.Links
import JCA.Unary.GuardExamples

namespace JCA.Unary.Examples

/-- One selector either copies x to y or forces x to be empty. -/
def copies : Guarded.GuardList Unit Nat Nat := [⟨(7,true),[x],[y]⟩,⟨(7,false),[x],[]⟩]

theorem simple : Links.Simple copies := by simp [Links.Simple,Links.SimpleSide,copies,x,y]

theorem needsGeneral : ¬Links.Simple guardedRow := by
  simp [Links.Simple,Links.SimpleSide,guardedRow]

theorem counts :
    (Links.compile (choose true) copies fixedRow).length = 242 ∧
    (Guarded.compile (choose true) copies fixedRow).length = 1184 := by
  rw [Links.compile_size,Guarded.compile_size]
  decide

set_option maxRecDepth 2048 in
theorem canCopy : CNF.accepts (Guarded.extend (fun _ => true) (fun _ => 1))
    (Links.build (choose true) copies fixedRow) := by decide

theorem cannotErase : CNF.accepts (Guarded.extend (fun _ => false) (fun _ => 1))
    (Links.build (choose false) copies fixedRow) = false := by decide

theorem copySolvable : Words.Solvable (Words.number (Links.reduce () (choose true) copies fixedRow)) := by
  rw [Links.numbered_iff _ _ _ _ simple,← Links.build_iff _ _ _ simple]
  exact ⟨_,(CNF.accepts_iff ..).mp canCopy⟩

theorem eraseImpossible : ¬Words.ThreeSAT.Sat (Links.compile (choose false) copies fixedRow) := by
  rw [Links.compile_iff _ _ _ simple]
  rintro ⟨σ,v,h⟩
  have flag : v 7 = false := by simpa [choose] using h.1 _ (.head _)
  have empty : Words.eval σ [x] = [] := h.2.1 _ (.tail _ (.head _)) flag
  have letter : Words.eval σ [x] = [()] := h.2.2 _ (.head _)
  exact List.cons_ne_nil _ _ (letter.symm.trans empty)

end JCA.Unary.Examples
