import JCA.StackLog.Words

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

def left (e : Edge Q A) := if e.side then Op.stay else e.op
def right (e : Edge Q A) := if e.side then e.op else Op.stay

theorem step_iff (e : Edge Q A) (x y : Config Q A) :
    e.Step x y ↔ x.state = e.src ∧ y.state = e.tgt ∧
      (left e).Step x.left y.left ∧ (right e).Step x.right y.right := by
  obtain ⟨p,q,(_|_),op⟩ := e <;> cases x <;> cases y <;>
    simp [Edge.Step,atSide,left,right,Op.Step,eq_comm, and_assoc,and_comm,and_left_comm]

variable (M : List (Edge Q A))

inductive Kind where
  | letter (a : A) | raw | column (m : Op A)
  | first (i : Fin M.length) | second (i : Fin M.length)
  | step | trace | accept | bad
  deriving DecidableEq

def start : Token M → Kind M
  | .symbol a => .letter a
  | .state _ | .bottom | .nil => .raw
  | .move m => .column m
  | .use i => .first i
  | .stop => .trace

variable [DecidableEq A]

def join : Kind M → Kind M → Kind M
  | .letter _, .raw | .raw, .raw => .raw
  | .letter _, .column m => if m = .empty then .bad else .column m
  | .first i, .column m => if left (M.get i) = m then .second i else .bad
  | .second i, .column m => if right (M.get i) = m then .step else .bad
  | .step, .trace => .trace
  | .trace, .raw => .accept
  | _, _ => .bad

def parse : Log M → Kind M
  | .leaf t => start M t
  | .fork l r => join M (parse l) (parse r)

theorem accept_iff (t u : Log M) :
    parse M (.fork t u) = .accept ↔ parse M t = .trace ∧ parse M u = .raw := by
  rw [parse]
  cases parse M t <;> cases parse M u <;> simp [join] <;> split <;> simp

theorem parse_word (w : List A) : parse M (word M w) = .raw := by
  suffices ∀ t, parse M t = .raw → parse M (extend M w t) = .raw from this _ rfl
  induction w with
  | nil => exact fun _ h => h
  | cons a w ih =>
    intro t h
    rw [extend]; apply ih
    rw [parse,h]; rfl

theorem parse_record (x : Config Q A) : parse M (record M x) = .raw := by
  rw [record,parse,parse,parse_word,parse_word]
  rfl

end JCA.StackLog
