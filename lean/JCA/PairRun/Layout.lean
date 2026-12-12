import JCA.PairWords.Sample
import JCA.GroupRun.Layout
import JCA.OffsetRun.Layout

namespace JCA.PairRun
open PairWords
open GroupRun (stride slot slot_lt same_slot)
open Words (Letter Signature Gate System)
variable {S A : Type} {rank : S → Nat} {n m : Nat}

/-- Pairs of adjacent coordinates: the datum and remainder of each
    group, followed by input and output at each reserved port. -/
def count (n : Nat) := 2*n + 2*(n*stride n)

def index : Wire n → Fin (count n)
  | .z i => ⟨2*i.val,by unfold count; omega⟩
  | .rest i => ⟨2*i.val+1,by unfold count; omega⟩
  | .h i j => ⟨2*n+2*slot i j,by have := slot_lt i j; unfold count; omega⟩
  | .y i j => ⟨2*n+2*slot i j+1,by have := slot_lt i j; unfold count; omega⟩

theorem injective {x y : Wire n} (eq : index x = index y) : x = y := by
  have h := congrArg Fin.val eq
  cases x <;> cases y <;> simp only [index] at h <;> try omega
  all_goals try (congr 1; apply Fin.ext; omega)
  all_goals
    rename_i i j r u
    have e : slot i j = slot r u := by omega
    obtain rfl := same_slot e
    have : j = u := Fin.ext (Nat.add_left_cancel e)
    rw [this]

abbrev Term (rank : S → Nat) (n : Nat) := Pattern rank (Fin (count n))
abbrev Page (rank : S → Nat) (n : Nat) := Constraint rank (Fin (count n))

def var (w : Wire n) : Term rank n := .hole (index w)
def number (e : Eqn rank (Wire n)) := e.map var
def indexed (es : Clause rank n) : Page rank n := es.map number

@[simp] theorem indexed_append (es fs : Clause rank n) :
    indexed (es ++ fs) = indexed es ++ indexed fs := List.map_append

structure Packet (rank : S → Nat) where
  n : Nat
  meet : Page rank n
  pins : Page rank n
  sample : Page rank n

namespace Packet
variable (p : Packet rank)

def D : Bool → Page rank p.n
  | false => p.meet
  | true => p.sample

def C : Bool → Page rank p.n
  | false => p.pins
  | true => []

def Yes := HasAnswer p.D p.C
def order := [false,true]
def size (alphabet : List S) := Direct.size alphabet order p.D p.C

theorem cover (i : Bool) : i ∈ order := by cases i <;> simp [order]
theorem last_empty : p.C true = [] := rfl
theorem two_rows : order.length = 2 := rfl

end Packet

variable (s : Signature rank) (b : Letter rank) (f : A → Nat)

def build (ls : List (Gate A (Fin m))) : Packet rank :=
  let k := ls.length
  ⟨extent m k,indexed (meet rank (extent m k)),indexed (pins s b (extent m k)),
    indexed (sample s b f ls.get)⟩

theorem build_iff (ls : List (Gate A (Fin m))) :
    (build s b f ls).Yes ↔ HasAnswer (pre (sample s b f ls.get)) (post s b (extent m ls.length)) := by
  let d := pre (sample s b f ls.get)
  let c := post s b (extent m ls.length)
  have hd : (build s b f ls).D = OffsetRun.place index ∘ d := by funext i; cases i <;> rfl
  have hc : (build s b f ls).C = OffsetRun.place index ∘ c := by funext i; cases i <;> rfl
  rw [Packet.Yes,hd,hc]
  exact OffsetRun.renumber s.base index injective false listed LowerRun.covered d c

def compile (es : System A (Fin m)) :=
  build s b f (Offsets.program m (Words.Normalize.emit 0 es))

end JCA.PairRun
