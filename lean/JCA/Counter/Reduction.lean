import JCA.Counter.Hypotheses
import JCA.TreeTest.System

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S)) (ss : Binary.Cover S) (x z : Config S)

def pair : Binary.Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

def three : Binary.Cover (Option Bool) :=
  ⟨[none,some false,some true],by rintro (_|(_|_)) <;> simp⟩

variable [DecidableEq S]

def check : TreeTest.Goal (Token M) Bool :=
  (parser M ss).compare (.fork (.leaf (.inr false)) (.leaf (.inr true)))
    (.fork (.leaf (.inl .done)) (.leaf (.inl .nil)))

theorem check_iff (d : Bool → Log M) :
    (check M ss).Holds d ↔ scan M (.fork (d false) (d true)) = .accept := by
  rw [check,TreeTest.Machine.compare_iff,parse]
  rfl

def goals : Option Bool → TreeTest.Goal (Token M) Bool
  | none => check M ss
  | some b => projection M ss z b x

/-- Exactly two variables and three rigid equations. The first
    recognizes transition records. The others read the sources
    and targets of those records. -/
def rigid := TreeTest.Goal.system three (tokens M ss) pair .nil (goals M ss x z)

theorem solves (d : Bool → Log M) :
    (rigid M ss x z).Solves d ↔ Valid M x z (d false) (d true) := by
  rw [rigid,TreeTest.Goal.system_iff]
  simp [Option.forall,Bool.forall_bool,goals,check_iff,projection_iff,Valid]

theorem reduction : (∃ d, (rigid M ss x z).Solves d) ↔ Run M x z := by
  rw [← valid_iff]
  constructor
  · rintro ⟨d,h⟩
    exact ⟨_,_,(solves ..).mp h⟩
  · rintro ⟨t,u,h⟩
    exact ⟨fun b => if b then u else t,(solves ..).mpr h⟩

/-- Changing the initial configuration changes only one right side. -/
theorem uniform (y : Config S) :
    (rigid M ss x z).rules = (rigid M ss y z).rules ∧
    (rigid M ss x z).lhs = (rigid M ss y z).lhs ∧
    ∀ i, i ≠ some false → (rigid M ss x z).rhs i = (rigid M ss y z).rhs i := by
  refine ⟨funext ?_,funext ?_,?_⟩
  · rintro (_|_) <;> rfl
  · rintro (_|_) <;> rfl
  · rintro (_|(_|_)) h <;> first | rfl | exact (h rfl).elim

end JCA.Counter
