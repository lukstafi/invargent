import JCA.Turing.Compiler
import JCA.Stacks.Path

namespace JCA.Turing
open Stacks

def Dir.cost : Dir → Nat
  | .left => 4
  | .stay => 2
  | .right => 2

theorem Dir.cost_range (d : Dir) : 2 ≤ d.cost ∧ d.cost ≤ 4 := by
  cases d <;> decide

variable {Q A : Type} (M : Machine Q A) (qs : Binary.Cover Q) (alphabet : Binary.Cover A)

def scanned (x : Window Q A) : Config (State Q A) A :=
  ⟨dispatch M x.state (Window.top M.blank x.right),x.left,x.right.tail⟩

theorem scan (x : Window Q A) :
    Step (compile M qs alphabet) (pack x) (scanned M x) := by
  apply (step_iff _ _ _ _ _).mpr
  obtain ⟨q,l,r⟩ := x
  cases r <;> rfl

theorem respond_step (x : Window Q A) (y : Config (State Q A) A) :
    Step (compile M qs alphabet) (scanned M x) y ↔
      (match Window.read M x with
        | none => sweep
        | some t => respond (some t)).exec x.left x.right.tail = some y := by
  rw [step_iff]
  unfold scanned
  simp only [dispatch, Window.read]
  cases e : M.next x.state (Window.top M.blank x.right) <;> simp [code,e]

/-- A left move first puts the written symbol back, then transfers
    the left top (blank on underflow) onto the right stack. -/
theorem execute {x : Window Q A} {q : Q} {a : A} {d : Dir}
    (h : Window.read M x = some (q,a,d)) :
    Path (Step (compile M qs alphabet)) d.cost (pack x)
      (pack (x.move M.blank q a d)) := by
  cases d
  · let u : Config (State Q A) A := ⟨.turn q,x.left,a::x.right.tail⟩
    let v : Config (State Q A) A :=
      ⟨.resume q (Window.top M.blank x.left),x.left.tail,a::x.right.tail⟩
    refine .cons (scan _ _ _ _) (.cons (y := u) ?_ (.cons (y := v) ?_ (.cons ?_ (.refl _))))
    · rw [respond_step,h]
      rfl
    · apply (step_iff _ _ _ _ _).mpr
      obtain ⟨s,l,r⟩ := x
      cases l <;> rfl
    · exact (step_iff _ _ _ _ _).mpr rfl
  · refine .cons (scan _ _ _ _) (.cons ?_ (.refl _))
    rw [respond_step,h]
    rfl
  · refine .cons (scan _ _ _ _) (.cons ?_ (.refl _))
    rw [respond_step,h]
    rfl

theorem drain_right (r : List A) :
    Path (Step (compile M qs alphabet)) (r.length + 1) ⟨.drainR,[],r⟩ goal := by
  induction r with
  | nil => exact .cons ((step_iff _ _ _ _ _).mpr rfl) (.refl _)
  | cons a r ih => exact .cons ((step_iff _ _ _ _ _).mpr rfl) ih

theorem drain_left (l r : List A) :
    Path (Step (compile M qs alphabet)) (r.length + 2 + l.length) ⟨.drainL,l,r⟩ goal := by
  induction l with
  | nil => exact .cons ((step_iff _ _ _ _ _).mpr rfl) (drain_right _ _ _ r)
  | cons a l ih => exact .cons ((step_iff _ _ _ _ _).mpr rfl) ih

def cleanup (x : Window Q A) := x.right.tail.length + 2 + x.left.length + 1

theorem halt {x : Window Q A} (h : Window.read M x = none) :
    Path (Step (compile M qs alphabet)) (cleanup x) (pack x) goal := by
  refine .cons (scan _ _ _ _) ?_
  obtain ⟨s,l,r⟩ := x
  cases l with
  | nil =>
    refine .cons ?_ (drain_right _ _ _ r.tail)
    rw [respond_step,h]
    rfl
  | cons a l =>
    refine .cons ?_ (drain_left _ _ _ l r.tail)
    rw [respond_step,h]
    rfl

end JCA.Turing
