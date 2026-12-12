import JCA.Counter.Machine

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S))

/-- A counter uses unary notation. A move at the end of its spine
    supplies the last unit on just one side of a change by one. -/
inductive Token where
  | zero | nil | state (s : S)
  | move (m : Move) | instruction (i : Fin M.length) | done
  deriving DecidableEq

abbrev Log := Data (Token M)

def num : Nat → Log M
  | 0 => .leaf .zero
  | n+1 => .fork (.leaf .zero) (num n)

def record (x : Config S) : Log M :=
  .fork (.fork (.fork (.leaf (.state x.state)) (num M x.a)) (num M x.b)) (num M x.c)

theorem num_injective {n m : Nat} (h : num M n = num M m) : n = m := by
  induction n generalizing m with
  | zero => cases m <;> simp_all [num]
  | succ n ih =>
    cases m with
    | zero => cases h
    | succ m => exact congrArg Nat.succ (ih (Data.fork.inj h).2)

theorem record_injective {x y : Config S} (h : record M x = record M y) : x = y := by
  cases x
  cases y
  simp [record] at h
  obtain ⟨⟨⟨rfl,a⟩,b⟩,c⟩ := h
  rw [num_injective M a,num_injective M b,num_injective M c]

/-- The first view reads the source and appends the required final
    configuration. The second reads the target and stops immediately. -/
def image (z : Config S) (after : Bool) : Token M → Log M
  | .move .inc => num M (if after then 1 else 0)
  | .move .dec => num M (if after then 0 else 1)
  | .move _ => num M 0
  | .instruction i => .leaf (.state (if after then (M.get i).tgt else (M.get i).src))
  | .done => if after then .leaf .nil else .fork (record M z) (.leaf .nil)
  | t => .leaf t

def read (z : Config S) (after : Bool) : Log M → Log M
  | .leaf t => image M z after t
  | .fork l r => .fork (read z after l) (read z after r)

def Plain (t : Log M) := ∀ z b, read M z b t = t

theorem plain_num (n : Nat) : Plain M (num M n) := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro z b
    rw [num,read,ih z b]
    rfl

theorem plain_record (x : Config S) : Plain M (record M x) := by
  intro z b
  simp only [record,read,plain_num M _ z b]
  rfl

theorem plain_image (z : Config S) (b : Bool) (t : Token M) :
    Plain M (image M z b t) := by
  cases t with
  | move m => cases m <;> apply plain_num
  | done =>
    cases b
    · intro w c
      change read M w c (.fork (record M z) (.leaf .nil)) = _
      rw [read,plain_record M z w c]
      rfl
    · exact fun _ _ => rfl
  | _ => exact fun _ _ => rfl

end JCA.Counter
