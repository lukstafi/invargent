import InvarGenT.Symbolic.Coordinates
import InvarGenT.Symbolic.Miniscope

namespace InvarGenT.Symbolic.SortModel
open Form
variable {M : SortModel}

def above : List Name → Name
  | [] => 0
  | x :: xs => max (x+1) (above xs)

theorem lt_above {y : Name} {xs : List Name} (m : y ∈ xs) : y < above xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [above]
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left ..)
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.le_max_right ..)

def attempt (x : Name) (t : Term M) (p : Form M.language) : Option (Form M.language) :=
  match (replace x t).apply p with
  | some q => some q
  | none => aliasSubst x t (above (x :: t.reads ++ p.free)) p

theorem attempt_iff {x : Name} {t : Term M} {p q : Form M.language}
    (ok : attempt x t p = some q) (w : M.World) (ρ : Values M.language) :
    Holds w ρ q ↔ Holds w ((binding x t).put w ρ) p := by
  unfold attempt at ok
  split at ok
  · rename_i success
    cases ok
    exact (replace x t).apply_iff success w ρ
  · exact aliasSubst_iff (lt_above (by simp))
      (fun _ m => lt_above (.tail _ (List.mem_append_left _ m)))
      (fun _ m => lt_above (.tail _ (List.mem_append_right _ m))) ok w ρ

def eliminate (x : Name) (xs : List Name) (t : Term M) (p : Form M.language) : Form M.language :=
  match attempt x t p with
  | some q => .ex xs q
  | none =>
    let b := binding x t
    if Replace.clear b xs then .all [x] (.imp [b.equation] (.ex xs p))
    else .ex (x::xs) (.and (.atom b.equation) p)

theorem eliminate_iff {x : Name} {xs : List Name} {t : Term M}
    (distinct : x ∉ xs) (acyclic : x ∉ t.reads) (p : Form M.language)
    (w : M.World) (ρ : Values M.language) :
    Holds w ρ (eliminate x xs t p) ↔
      Holds w ρ (.ex (x::xs) (.and (.atom (Test.eq (.var x) t)) p)) := by
  let b := binding x t
  change _ ↔ Holds w ρ (.ex (b.name::xs) (.and (.atom b.equation) p))
  unfold eliminate
  split
  · rename_i ok
    rw [b.solve distinct acyclic,holds_ex]
    exact exists_congr fun τ => attempt_iff ok w (write xs ρ τ)
  · dsimp only
    split
    · rename_i clear
      exact (b.hoist ((Replace.clear_iff _).mp clear) acyclic p w ρ).symm
    · rfl

end InvarGenT.Symbolic.SortModel
