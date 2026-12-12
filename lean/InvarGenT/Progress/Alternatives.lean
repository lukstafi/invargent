import InvarGenT.Indexed.Guard
import InvarGenT.Linear.Pipeline

namespace InvarGenT.Progress.Screen
open Indexed Symbolic SortModel

abbrev Pair := Indexed.Num × Indexed.Num
abbrev Row := List Pair

def trueRow (ρ : Val) (r : Row) :=
  ∀ p ∈ r, val ρ p.1 ≤ val ρ p.2

/-- Negate one comparison over integers. -/
def fails (p : Pair) : Atom := .le (.app Op.add p.2 (.lit (1 : Int))) p.1

theorem fails_iff (ρ : Val) (p : Pair) : holds ρ (fails p) ↔ val ρ p.2 < val ρ p.1 := by
  change val ρ p.2 + 1 ≤ val ρ p.1 ↔ _
  omega

/-- The obligation language has no primitive disjunction. Each failure
    of the first row obliges a later row to succeed. -/
def disjoin : List Row → F
  | [] => impossible
  | row::rest => Form.conj (row.map fun p => .imp [fails p] (disjoin rest))

theorem disjoin_iff (ρ : Val) (rows : List Row) :
    valid ρ (disjoin rows) ↔ ∃ r ∈ rows, trueRow ρ r := by
  induction rows with
  | nil => exact ⟨fun h => (absurdity _ h).elim,by simp⟩
  | cons row rest ih =>
    rw [disjoin,valid,Form.holds_conj,List.forall_mem_map]
    change (∀ p ∈ row, allHold ρ [fails p] → valid ρ (disjoin rest)) ↔ _
    constructor
    · intro h
      by_cases first : trueRow ρ row
      · exact ⟨row,.head _,first⟩
      obtain ⟨p,bad⟩ := Classical.not_forall.mp first
      obtain ⟨mem,lt⟩ := Classical.not_imp.mp bad
      obtain ⟨r,m,ok⟩ := ih.mp (h p mem (by
        rw [allHold,List.forall_mem_cons]
        exact ⟨(fails_iff ..).mpr (Int.lt_of_not_ge lt),by simp⟩))
      exact ⟨r,.tail _ m,ok⟩
    · rintro ⟨r,m,ok⟩ p mem miss
      rcases List.mem_cons.mp m with rfl|later
      · exact ((Int.not_lt.mpr (ok _ mem)) ((fails_iff ..).mp (miss _ (.head _)))).elim
      · exact ih.mpr ⟨_,later,ok⟩

def goal {n : Nat} (ps : List Atom) (rows : Fin n → Option Row) :=
  require ps (disjoin ((List.ofFn rows).filterMap id))

theorem goal_iff {n : Nat} (ps : List Atom) (rows : Fin n → Option Row) (ρ : Val) :
    valid ρ (goal ps rows) ↔ allHold ρ ps → ∃ i r, rows i = some r ∧ trueRow ρ r := by
  rw [goal,require_iff,disjoin_iff]
  simp only [List.mem_filterMap,List.mem_ofFn,id_eq]
  constructor
  · intro h hp
    obtain ⟨r,⟨_,⟨i,rfl⟩,eq⟩,ok⟩ := h hp
    exact ⟨i,r,eq,ok⟩
  · intro h hp
    obtain ⟨i,r,eq,ok⟩ := h hp
    exact ⟨r,⟨_,⟨i,rfl⟩,eq⟩,ok⟩

def verify {n : Nat} (ps : List Atom) (rows : Fin n → Option Row) :=
  Linear.Presburger.verify 0 (goal ps rows)

theorem verify_iff {n : Nat} {ps : List Atom} {rows : Fin n → Option Row}
    (linear : Linear.Presburger.supported (goal ps rows)) :
    verify ps rows ↔ ∀ ρ, allHold ρ ps → ∃ i r, rows i = some r ∧ trueRow ρ r := by
  rw [verify,Linear.Presburger.verify_iff linear]
  exact forall_congr' (goal_iff ps rows)

theorem verified {n : Nat} {ps : List Atom} {rows : Fin n → Option Row}
    (h : verify ps rows) (ρ : Val) (holds : allHold ρ ps) :
    ∃ i r, rows i = some r ∧ trueRow ρ r :=
  (goal_iff ..).mp (Linear.Presburger.verify_sound h ρ) holds

end InvarGenT.Progress.Screen
