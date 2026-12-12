import JCA.TwoVars.Base
import JCA.TwoVars.ChoiceFork

namespace JCA.TwoVars
open Chains TwoRigid
variable {C S X : Type}

def pack : List (Raw C S) → Raw C S
  | [] => .leaf .guard
  | x::xs => .fork (.fork (.leaf .guard) x) (pack xs)

def expr : List (Term (Symbol C S) X) → Term (Symbol C S) X
  | [] => .leaf (.inl .guard)
  | x::xs => .fork (.fork (.leaf (.inl .guard)) x) (expr xs)

variable (P : Spec C S)

def Links : List (Raw C S) → List (Raw C S) → Prop
  | [], [] => True
  | x::xs, y::ys => Linked P x y ∧ Links xs ys
  | _, _ => False

private theorem read_cell (side : Bool) (x y : Raw C S) :
    read P side (.fork (.fork (.leaf .guard) x) y) =
      .fork (.fork (.leaf .guard) (read P side x)) (read P side y) := by
  rw [read_fork,read_fork]
  cases side <;> rfl

theorem read_pack (side : Bool) (d : X → Raw C S) (xs : List (Term (Symbol C S) X)) :
    read P side (value d (expr xs)) = pack (xs.map fun t => read P side (value d t)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [expr,value,value,value,read_cell,ih,List.map_cons,pack]

private theorem restore_guard {t : Raw C S}
    (e : read P false t = .leaf .guard) : t = .leaf .guard := by
  rw [read_left] at e
  cases t with
  | leaf a => cases a <;> cases e; rfl
  | fork l r =>
    change Spec.left (P.read false l) (P.read false r) = .leaf .guard at e
    unfold Spec.left at e
    split at e
    · split at e <;> cases e
    · contradiction

private theorem restore_fork {t x y : Raw C S}
    (e : read P false t = .fork x y) :
    ∃ l r, t = .fork l r ∧ read P false l = x ∧ read P false r = y := by
  cases t with
  | leaf a =>
    rw [read_left] at e
    cases a <;> cases e
  | fork l r =>
    refine ⟨l,r,rfl,?_⟩
    rw [read_fork] at e
    change Spec.left (read P false l) (read P false r) = .fork x y at e
    unfold Spec.left at e
    split at e
    · split at e
      · contradiction
      · cases e; exact ⟨by assumption,by assumption⟩
    · exact Data.fork.inj e

/-- The first reading fixes the spine and each guard. The second
    therefore exposes those same positions even if a leaf expands. -/
theorem bundle (xs ys : List (Raw C S)) :
    Linked P (pack xs) (pack ys) ↔ Links P xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact iff_of_true ⟨.leaf .guard,rfl,rfl⟩ True.intro
    | cons =>
      constructor
      · rintro ⟨t,l,r⟩
        obtain rfl := restore_guard P l
        cases r
      · exact False.elim
  | cons x xs ih =>
    constructor
    · rintro ⟨t,l,r⟩
      obtain ⟨u,v,rfl,a,b⟩ := restore_fork P l
      obtain ⟨g,w,rfl,c,d⟩ := restore_fork P a
      obtain rfl := restore_guard P c
      rw [read_cell] at r
      cases ys with
      | nil => cases r
      | cons y ys =>
        obtain ⟨m,n⟩ := Data.fork.inj r
        exact ⟨⟨w,d,(Data.fork.inj m).2⟩,(ih ys).mp ⟨v,b,n⟩⟩
    · intro h
      cases ys with
      | nil => exact False.elim h
      | cons y ys =>
        obtain ⟨⟨w,d,m⟩,tail⟩ := h
        obtain ⟨v,b,n⟩ := (ih ys).mpr tail
        refine ⟨.fork (.fork (.leaf .guard) w) v,?_,?_⟩
        · rw [read_cell,d,b,pack]
        · rw [read_cell,m,n,pack]

end JCA.TwoVars
