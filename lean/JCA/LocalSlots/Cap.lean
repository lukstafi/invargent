import JCA.LocalSlots.Portable

namespace JCA.LocalSlots.Linear
open Programs Pattern Branching Restricted

variable {S X H B : Type} {r : S → Nat} (P : Program r X) {d : Nat}

/-- A K tuple only inspects old constructors. Record the first d
    layers, using the same marker for all remaining subtrees. -/
def cap : Nat → P.Ty → Pattern r Unit
  | 0,_ => hole ()
  | n+1,.node (.original s) f => node s fun j => cap n (f j)
  | _+1,.node .tag _ | _+1,.node .result _ |
    _+1,.node (.field _) _ | _+1,.node .arrow _ => hole ()

def inflate (p : Pattern r Unit) : P.Ty := (P.extend.term p).eval (fun _ => P.R)

theorem shallow (d : Nat) (t : P.Ty) : Decision.height (cap P d t) ≤ d+1 := by
  induction d generalizing t with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    cases t with
    | node s f =>
      cases s with
      | original s =>
        rw [cap,← Decision.height_iff]
        exact fun j => (Decision.height_iff _).mpr (ih _)
      | tag | result | field | arrow => exact Nat.le_trans (Nat.le_refl 1) (Nat.succ_pos _)

theorem keeps {p : Pattern r B} {t : P.Ty} (small : Decision.height p ≤ d)
    (h : Sees (P.extend.term p) t) :
    Sees (P.extend.term p) (inflate P (cap P d t)) := by
  induction p generalizing d t with
  | hole => trivial
  | node s f ih =>
    cases d with
    | zero => simp [Decision.height] at small
    | succ d =>
      obtain ⟨g,rfl,e⟩ := h
      obtain hh := (Decision.height_iff _).mpr small
      exact ⟨_,rfl,fun j => ih j ((Decision.height_iff _).mp (hh j)) (e j)⟩

theorem stays (θ : H → P.Ty) (q : P.Term H) {p : Pattern r B}
    (small : Decision.height p ≤ d) (h : Sees (P.extend.term p) (q.eval θ)) :
    Sees (P.extend.term p) (q.eval (fun y => inflate P (cap P d (θ y)))) := by
  induction q generalizing p with
  | hole => exact keeps P small h
  | node s f ih =>
    cases p with
    | hole => trivial
    | node a g =>
      obtain ⟨u,e,seen⟩ := h
      have root := (Tree.node.inj e).1
      subst s
      have same := eq_of_heq (Tree.node.inj e).2
      refine ⟨_,rfl,fun j => ih j ?_ ?_⟩
      · apply Nat.le_trans _ small
        exact Nat.le_succ_of_le (le_max (List.mem_ofFn.mpr ⟨j,rfl⟩))
      · rw [show (f j).eval θ = u j from congrFun same j]
        exact seen j

def Tests := ∀ i, Restricted.Linear P.xs.items (intro P i)

def Small (d : Nat) := ∀ i x, Decision.height (P.K i x) ≤ d

theorem lower (lin : Tests P) (height : Small P d) {q : X → P.Term H}
    (ok : Accept P q) (i : Bool) :
    ∃ θ : H → P.Ty, inst (intro P i)
      (fun x => (q x).eval (fun y => inflate P (cap P d (θ y)))) := by
  obtain ⟨g,⟨θ,e⟩,h⟩ := (ok i).1
  have test := inst_iff P.R P.xs _ (lin i)
  refine ⟨θ,(test _).mpr fun x => stays P _ _ (height i x) ?_⟩
  rw [← e]
  exact (test _).mp h x

end JCA.LocalSlots.Linear
