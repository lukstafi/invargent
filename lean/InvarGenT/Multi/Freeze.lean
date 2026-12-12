import InvarGenT.Multi.PinnedBlocker

namespace InvarGenT.Lattice.Multi

namespace System
variable {α : Type} [DecidableEq α]

theorem complement (xs : List α) (f : α → Bool) :
    (xs.filter f).length + (residual xs (xs.filter f)).length = xs.length := by
  have eq : residual xs (xs.filter f) = xs.filter (fun x => !f x) := by
    apply List.filter_congr
    intro x m
    simp [m]
  rw [eq]
  clear eq
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : f x <;> simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,if_false,if_true,List.length_cons] <;> omega

end System

namespace Task
variable {p : Order} (D : Task p)

/-- Freeze whole outputs. This can certify a plan without constructing
    the graph, at the price of possibly pinning unnecessary cells. -/
def freeze (f : Name → Bool) := {D with hidden := D.hidden.filter (fun x => !f x)}
def pins (f : Name → Bool) := D.cells.filter fun a => f a.output

theorem pins_size (f : Name → Bool) :
    (D.pins f).length + (System.residual D.cells (D.pins f)).length = D.cells.length :=
  System.complement _ _

theorem frozen_width (f : Name → Bool) {v : Point p} (m : v ∈ D.rows)
    (a : Bits (Cell p)) (t : Tree p) (h : ∀ x ∈ t.reads, x ∈ Point.names D.goals) :
    ((D.translate v t).pin (D.pins f) a).width = (D.freeze f).width .low t := by
  induction t with
  | name x =>
    by_cases hidden : x ∈ D.hidden
    · have reach := D.reachable ((D.mem_active x).mpr ⟨hidden,h _ (.head _)⟩) m
      have mem : D.cell x v ∈ D.pins f ↔ f x := by
        simp only [pins,List.mem_filter,reach,true_and]
        rfl
      cases bit : f x <;>
        simp [translate,hidden,Circuit.pin,mem,bit,Circuit.width,width,freeze]
    · simp [translate,hidden,Circuit.pin,Circuit.width,width,freeze]
  | join l r ih jh | meet l r ih jh =>
    rw [Tree.reads,List.forall_mem_append] at h
    simp only [translate,Circuit.pin,Circuit.width,width,ih h.1,jh h.2]
  | _ => rfl

theorem freeze_valid (f : Name → Bool) (h : (D.freeze f).horn .low) :
    D.Valid (.low,D.pins f) := by
  intro a
  simp only [oriented,System.horn,System.pin,List.all_eq_true,List.forall_mem_map,
    decide_eq_true_eq]
  intro r m
  rcases List.mem_append.mp m with link | goal
  · obtain ⟨x,_,y,_,_,_,rfl⟩ := (mem_links ..).mp link
    by_cases hit : y ∈ D.pins f <;> simp [Multi.link,Circuit.pin,hit,Circuit.width]
  · obtain ⟨v,mv,goal⟩ := List.mem_flatMap.mp goal
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp goal
    have read : ∀ x ∈ e.right.reads, x ∈ Point.names D.goals := fun x m =>
      List.mem_flatMap.mpr ⟨e,me,List.mem_append_right _ m⟩
    rw [requirement,D.frozen_width f mv a e.right read]
    rw [horn,List.all_eq_true] at h
    exact of_decide_eq_true (h _ me)

end Task
end InvarGenT.Lattice.Multi
