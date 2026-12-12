import JCA.TreeTest.Sharing

/- Finite tree recognizers with a Boolean acceptance test. The state
   type may vary from one goal to the next. -/
namespace JCA.OneRigidVar
open Chains TreeTest

variable {C A B : Type}

def product (xs : Binary.Cover A) (ys : Binary.Cover B) : Binary.Cover (A × B) where
  items := xs.items.flatMap fun x => ys.items.map (x,·)
  complete := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨_,xs.complete x,List.mem_map.mpr ⟨_,ys.complete y,rfl⟩⟩

theorem length_product (xs : Binary.Cover A) (ys : Binary.Cover B) :
    (product xs ys).items.length = xs.items.length * ys.items.length := by
  unfold product
  dsimp only
  induction xs.items with
  | nil => simp
  | cons x tail ih => simp [ih,Nat.succ_mul,Nat.add_comm]

structure Recognizer (C : Type) where
  State : Type
  eq : DecidableEq State
  machine : Machine C State
  accept : State → Bool

namespace Recognizer
variable (L R : Recognizer C)

def size := L.machine.states.items.length

def accepts (t : Data C) := L.accept (L.machine.eval t)

def all (constants : Binary.Cover C) : Recognizer C where
  State := Unit
  eq := inferInstance
  machine := ⟨constants,⟨[()],by simp⟩,fun _ => (),fun _ _ => ()⟩
  accept _ := true

def complement : Recognizer C where
  State := L.State
  eq := L.eq
  machine := L.machine
  accept s := !L.accept s

def combine (f : Bool → Bool → Bool) : Recognizer C where
  State := L.State × R.State
  eq := by
    letI := L.eq
    letI := R.eq
    exact inferInstance
  machine := {
    constants := L.machine.constants
    states := product L.machine.states R.machine.states
    leaf := fun c => (L.machine.leaf c,R.machine.leaf c)
    fork := fun a b => (L.machine.fork a.1 b.1,R.machine.fork a.2 b.2)
  }
  accept s := f (L.accept s.1) (R.accept s.2)

theorem size_combine (f) : (L.combine R f).size = L.size * R.size :=
  length_product _ _

theorem accepts_combine (f) (t : Data C) :
    (L.combine R f).accepts t = f (L.accepts t) (R.accepts t) := by
  have e : (L.combine R f).machine.eval t = (L.machine.eval t,R.machine.eval t) := by
    induction t with
    | leaf => rfl
    | fork l r ih jh => rw [Machine.eval,ih,jh]; rfl
  rw [accepts,e]
  rfl

theorem accepts_complement (t : Data C) : L.complement.accepts t = !L.accepts t := rfl

/-- Select one accepting representative. -/
def choose : Option (Data C) :=
  letI := L.eq
  (L.machine.table.find? (fun e => L.accept e.1)).map Prod.snd

def shared : List (Data C) :=
  letI := L.eq
  L.machine.witnesses

theorem closed : ClosedList L.shared :=
  letI := L.eq
  L.machine.closed_witnesses

theorem length_shared : L.shared.length ≤ L.size :=
  letI := L.eq
  L.machine.length_witnesses

theorem chosen {t : Data C} (h : L.choose = some t) :
    L.accepts t ∧ t ∈ L.shared := by
  letI := L.eq
  obtain ⟨⟨a,u⟩,found,rfl⟩ := Option.map_eq_some.mp h
  have m := List.mem_of_find?_eq_some found
  constructor
  · rw [accepts,L.machine.valid_table _ m]
    have h' := List.find?_some found
    exact h'
  · exact List.mem_map.mpr ⟨_,m,rfl⟩

theorem choose_iff : L.choose.isSome ↔ ∃ t, L.accepts t := by
  letI := L.eq
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
    exact ⟨t,(L.chosen ht).1⟩
  · rintro ⟨t,ht⟩
    obtain ⟨u,m⟩ := L.machine.reached t
    change (Prod.snd <$> (L.machine.table.find? fun e => L.accept e.1)).isSome = true
    rw [Option.isSome_map]
    exact List.find?_isSome.mpr ⟨(_,u),m,ht⟩

end Recognizer
end JCA.OneRigidVar
