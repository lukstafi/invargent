import JCA.Unary.CheckCNF
import JCA.Unary.GuardWitness
import JCA.Unary.Examples

namespace JCA.Unary.Examples

/-- A selector alone already tests clause normalization and numbering. -/
def onlyFlag := Guarded.compile [[(1,true)]] ([] : Guarded.GuardList Empty Empty Nat) []
def table := CNF.tape 24 (fun i => i = 3 || i = 6 || i = 8)

theorem accepted : CNF.check onlyFlag table := by decide
theorem badFlag : CNF.check onlyFlag (CNF.tape 24 (fun i => i = 3 || i = 8)) = false := by decide
theorem tooShort : CNF.check onlyFlag table.tail = false := by decide

theorem conflict : ¬Words.ThreeSAT.Sat
    (Guarded.compile [[]] ([] : Guarded.GuardList Empty Empty Nat) []) := by
  rw [Guarded.compile_iff]
  rintro ⟨_,_,h⟩
  obtain ⟨_,mem,_⟩ := h.1 _ (.head _)
  contradiction

/-- Evaluate all clauses of one arithmetic guard directly in the kernel. -/
def impossibleRow : Guarded.GuardList Unit Nat Nat := [⟨(7,true),[g],[]⟩]

theorem switchOff : CNF.accepts (Guarded.extend (fun _ => false) (fun _ => 0))
    (Guarded.build [] impossibleRow []) := by decide

theorem switchOn : CNF.accepts (Guarded.extend (fun _ => true) (fun _ => 0))
    (Guarded.build [] impossibleRow []) = false := by decide

/-- The unguarded row sets x to one letter. The guarded row demands
    twice the length of x be one. -/
def guardedRow : Guarded.GuardList Unit Nat Nat := [⟨(7,true),[x,x],[g]⟩]
def fixedRow : System Unit Nat := [([x],[g])]
def choose (b : Bool) := [[(7,b)]]

theorem disabled : Words.ThreeSAT.Sat (Guarded.compile (choose false) guardedRow fixedRow) := by
  rw [Guarded.compile_iff]
  refine ⟨fun _ => [()],fun _ => false,?_⟩
  simp [Words.Guarded,Words.Allowed,Words.Guard.Holds,Words.Satisfies,choose,guardedRow,
    fixedRow,x,g]

theorem enabled : ¬Words.ThreeSAT.Sat (Guarded.compile (choose true) guardedRow fixedRow) := by
  rw [Guarded.compile_iff]
  rintro ⟨σ,v,h⟩
  have flag : v 7 = true := by simpa [choose] using h.1 _ (.head _)
  have eq := h.2.1 _ (.head _) flag
  apply no_half
  exact ⟨σ,List.forall_mem_cons.mpr ⟨eq,by simp⟩⟩

theorem numbered_reject :
    ¬Words.Solvable (Words.number (Guarded.reduce () (choose true) guardedRow fixedRow)) := by
  rw [Guarded.numbered_iff,← Guarded.compile_iff]
  exact enabled

theorem tiny_accept : ∃ τ,
    Words.Satisfies τ (Words.number (Guarded.reduce () (choose false) guardedRow fixedRow)) ∧
      ∀ i, (τ i).length ≤ 2 := by
  rw [Guarded.tiny_iff,← Guarded.compile_iff]
  exact disabled

theorem unary_size : (CNF.compile unique).length = 2806 := by rw [CNF.compile_size]; decide
theorem unary_reject : ¬Words.ThreeSAT.Sat (CNF.compile half) :=
  fun h => no_half ((CNF.compile_iff half).mp h)

end JCA.Unary.Examples
