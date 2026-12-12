import JCA.Repeated.Shift

/- A deterministic machine with five stacks. In one step its finite
   control reads the five top letters and replaces each by a finite
   word. The empty stack has its own observation. -/
namespace JCA.Repeated.Stacks
open Binary History

structure Five (A : Type) where
  l : A
  r : A
  x : A
  y : A
  k : A
  deriving DecidableEq

variable {A B Q : Type}

def Five.map (v : Five A) (f : A → B) : Five B :=
  ⟨f v.l,f v.r,f v.x,f v.y,f v.k⟩

inductive Field where
  | l | r | x | y | k
  deriving DecidableEq

def get (v : Five A) : Field → A
  | .l => v.l
  | .r => v.r
  | .x => v.x
  | .y => v.y
  | .k => v.k

abbrev Stack (A : Type) := List A
abbrev Store (A : Type) := Five (Stack A)
abbrev Heads (A : Type) := Five (Option A)

structure Frame (Q A : Type) where
  pc : Q
  v : Store A
  deriving DecidableEq

abbrev Event (Q A : Type) := Q × Heads A

structure Engine (Q A : Type) where
  apply : Event Q A → Frame Q A
  stop : Frame Q A

def heads (c : Frame Q A) : Event Q A := (c.pc,c.v.map List.head?)
def tails (c : Frame Q A) : Store A := c.v.map List.tail

def extend (c : Frame Q A) (t : Store A) : Frame Q A :=
  ⟨c.pc,c.v.l ++ t.l,c.v.r ++ t.r,c.v.x ++ t.x,c.v.y ++ t.y,c.v.k ++ t.k⟩

def first (e : Event Q A) : Frame Q A := ⟨e.1,e.2.map Option.toList⟩

def Fits (a : Option A) (l : Stack A) := a = none → l = []

def Agrees (e : Event Q A) (t : Store A) :=
  Fits e.2.l t.l ∧ Fits e.2.r t.r ∧ Fits e.2.x t.x ∧ Fits e.2.y t.y ∧ Fits e.2.k t.k

@[simp] theorem first_view (c : Frame Q A) : extend (first (heads c)) (tails c) = c := by
  have one (x : List A) : x.head?.toList ++ x.tail = x := by cases x <;> rfl
  simp [extend,first,heads,tails,Five.map,one]

theorem agrees (v : Frame Q A) : Agrees (heads v) (tails v) := by
  have ok (x : List A) : Fits x.head? x.tail := by cases x <;> simp [Fits]
  exact ⟨ok _,ok _,ok _,ok _,ok _⟩

theorem view_first {e : Event Q A} {t : Store A} (ok : Agrees e t) :
    heads (extend (first e) t) = e ∧ tails (extend (first e) t) = t := by
  have one {a : Option A} {x : List A} (h : Fits a x) :
      (a.toList ++ x).head? = a ∧ (a.toList ++ x).tail = x := by
    cases a with
    | none => rw [h rfl]; exact ⟨rfl,rfl⟩
    | some => exact ⟨rfl,rfl⟩
  obtain ⟨l,r,x,y,k⟩ := ok
  simp only [extend,first,heads,tails,Five.map,(one l).1,(one l).2,
    (one r).1,(one r).2,(one x).1,(one x).2,(one y).1,(one y).2,(one k).1,(one k).2]
  simp

namespace Engine
variable (E : Engine Q A)

def step (v : Frame Q A) := extend (E.apply (heads v)) (tails v)

inductive Runs : Frame Q A → Prop
  | done : Runs E.stop
  | more {x} : Runs (E.step x) → Runs x

theorem transition {e : Event Q A} {t : Store A} (ok : Agrees e t) :
    E.step (extend (first e) t) = extend (E.apply e) t := by
  rw [step,(view_first ok).1,(view_first ok).2]

end Engine
end JCA.Repeated.Stacks
