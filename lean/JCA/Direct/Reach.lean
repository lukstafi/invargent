import JCA.Direct.Switches
import JCA.Direct.Edges

namespace JCA.Direct
open Words Monadic
variable {B V : Type} [DecidableEq V]

abbrev Edge (B V : Type) := B × V × V

def active (v : B → Bool) (es : List (Edge B V)) :=
  (es.filter (fun e => v e.1)).map Prod.snd

def reach (v : B → Bool) (es : List (Edge B V)) (x y : V) :=
  classes (active v es) x = classes (active v es) y

theorem reach_cons (v : B → Bool) (es : List (Edge B V)) (s : B) (a b x y : V) :
    reach v ((s,a,b)::es) x y ↔
      reach v es x y ∨ (v s ∧
        ((reach v es x a ∧ reach v es y b) ∨ (reach v es x b ∧ reach v es y a))) := by
  cases h : v s
  · simp [reach,active,h]
  · simp only [reach,active,List.filter_cons,h,if_true,List.map_cons,true_and]
    exact classes_step

def book (v : B → Bool) (es : List (Edge B V)) (k : Nat) (x y : V) : Bool :=
  let g := active v (es.drop (es.length - k))
  decide (classes g x = classes g y)

theorem book_last (v : B → Bool) (es : List (Edge B V)) (x y : V) :
    book v es es.length x y ↔ reach v es x y := by simp [book,reach]

theorem book_prev (v : B → Bool) {es : List (Edge B V)} (e) {k} (le : k ≤ es.length)
    (x y : V) : book v (e::es) k x y = book v es k x y := by
  simp only [book,List.length_cons,Nat.succ_sub le,List.drop_succ_cons]

variable (vs : List V) (R : Nat → V → V → B)

def table : List (Edge B V) → CNF B
  | [] => vs.flatMap fun x => vs.flatMap fun y => force (R 0 x y) (decide (x = y))
  | (s,a,b)::es =>
    let old := R es.length
    (vs.flatMap fun x => vs.flatMap fun y =>
      update s (R (es.length+1) x y) (old x y) (old x a) (old y b)
        (old x b) (old y a)) ++ table es

variable (all : ∀ x, x ∈ vs) (v : B → Bool)

theorem table_write (es : List (Edge B V))
    (spec : ∀ k, k ≤ es.length → ∀ x y, v (R k x y) = book v es k x y) :
    Allowed v (table vs R es) := by
  induction es with
  | nil =>
    simp only [table,allows_each,allows_force]
    intro x _ y _
    rw [spec 0 (Nat.zero_le _)]
    rfl
  | cons e es ih =>
    obtain ⟨s,a,b⟩ := e
    have prev (k) (le : k ≤ es.length) (x y) : v (R k x y) = book v es k x y :=
      (spec k (by simp; omega) _ _).trans (book_prev v _ le x y)
    rw [table,allows_both]
    refine ⟨?_,ih prev⟩
    simp only [allows_each,allows_update]
    intro x _ y _
    have last := spec _ (Nat.le_refl _)
    simp only [List.length_cons] at last
    rw [last]
    simp only [prev es.length (Nat.le_refl _),book_last]
    exact (book_last v ((s,a,b)::es) _ _).trans (reach_cons ..)

include all in
theorem table_read {es : List (Edge B V)} (ok : Allowed v (table vs R es)) (x y) :
    v (R es.length x y) ↔ reach v es x y := by
  induction es generalizing x y with
  | nil =>
    simp only [table,allows_each,allows_force] at ok
    simp [ok x (all x) y (all y),reach,active,classes]
  | cons e es ih =>
    obtain ⟨s,a,b⟩ := e
    rw [table,allows_both] at ok
    simp only [allows_each,allows_update] at ok
    rw [List.length_cons,ok.1 x (all x) y (all y),reach_cons]
    simp only [ih ok.2]

end JCA.Direct
