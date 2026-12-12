import JCA.Stacks.Weighted
import JCA.Stacks.Program

namespace JCA.Stacks
open Orient

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A)) (initial : Config Q A)

/-- A program step enters a block exactly when it leaves a public state. -/
def countEntry (x : Counter.Config (Control c M)) : Nat :=
  match x.state with
  | .main _ => 1
  | .inside _ _ => 0

/-- The ledger counts commands on entry. Inside a command it stores
    the charge at entry plus the difference of the two clock readings. -/
def Open (n k : Nat) (i : Fin M.length) (p : Block.Phase c.base) (a b t : Nat) :=
  let e := M.get i
  ∃ m l xs ys, n = m+1 ∧ Weighted c M m l initial (atSide e.side e.src xs ys) ∧
    c.pack ys = b ∧ e.op.guard.Step (c.pack xs) (c.pack xs) ∧
    e.op.pending c (e.op.start c) (c.pack xs) 0 = e.op.pending c p a t ∧
    t ≤ e.op.pending c p a t ∧
    (k : Int) + e.op.clock c p a t = l + 1 + e.op.clock c (e.op.start c) (c.pack xs) 0

def Ledger (n k : Nat) (x : Counter.Config (Control c M)) :=
  match x.state with
  | .main q => x.c = 0 ∧ ∃ xs ys, Weighted c M n k initial ⟨q,xs,ys⟩ ∧
      c.pack xs = x.a ∧ c.pack ys = x.b
  | .inside i p => Open c M initial n k i p (if (M.get i).side then x.b else x.a)
      (if (M.get i).side then x.a else x.b) x.c

variable (n k : Nat)

theorem ledger_main (side : Bool) (q : Q) (a b t : Nat) :
    Ledger c M initial n k (pose side (.main q) a b t) ↔
      t = 0 ∧ ∃ xs ys, Weighted c M n k initial (atSide side q xs ys) ∧
        c.pack xs = a ∧ c.pack ys = b := by
  cases side
  · exact Iff.rfl
  · constructor
    · rintro ⟨rfl,xs,ys,h,u,v⟩
      exact ⟨rfl,ys,xs,h,v,u⟩
    · rintro ⟨rfl,xs,ys,h,u,v⟩
      exact ⟨rfl,ys,xs,h,v,u⟩

theorem ledger_inside (i : Fin M.length) (p : Block.Phase c.base) (a b t : Nat) :
    Ledger c M initial n k (pose (M.get i).side (.inside i p) a b t) ↔
    Open c M initial n k i p a b t := by
  simp only [Ledger,pose]
  cases (M.get i).side <;> rfl

theorem ledger_encode (x : Config Q A) :
    Ledger c M initial n k (encode c M x) ↔ Weighted c M n k initial x := by
  obtain ⟨q,xs,ys⟩ := x
  constructor
  · rintro ⟨_,us,vs,h,u,v⟩
    obtain rfl : us = xs := c.injective u
    obtain rfl : vs = ys := c.injective v
    exact h
  · exact fun h => ⟨rfl,xs,ys,h,rfl,rfl⟩

end JCA.Stacks
