import JCA.Stacks.Program

namespace JCA.Stacks
open Orient

variable {Q A : Type} (c : Codec A) (M : List (Edge Q A)) (initial : Config Q A)

/-- Inside a block we remember a reachable pair of stacks at its
    entry. We only need the test and arithmetic invariant since then. -/
def Payload (i : Fin M.length) (p : Block.Phase c.base) (a b t : Nat) :=
  let e := M.get i
  ∃ xs ys, Run M initial (atSide e.side e.src xs ys) ∧ c.pack ys = b ∧
    e.op.guard.Step (c.pack xs) (c.pack xs) ∧
    e.op.pending c (e.op.start c) (c.pack xs) 0 = e.op.pending c p a t

def Trace (x : Counter.Config (Control c M)) :=
  match x.state with
  | .main q => x.c = 0 ∧ ∃ xs ys, Run M initial ⟨q,xs,ys⟩ ∧ c.pack xs = x.a ∧ c.pack ys = x.b
  | .inside i p => Payload c M initial i p (if (M.get i).side then x.b else x.a)
      (if (M.get i).side then x.a else x.b) x.c

theorem trace_main (side : Bool) (q : Q) (a b t : Nat) :
    Trace c M initial (pose side (.main q) a b t) ↔
      t = 0 ∧ ∃ xs ys, Run M initial (atSide side q xs ys) ∧ c.pack xs = a ∧ c.pack ys = b := by
  cases side
  · exact Iff.rfl
  · constructor
    · rintro ⟨rfl,xs,ys,h,u,v⟩
      exact ⟨rfl,ys,xs,h,v,u⟩
    · rintro ⟨rfl,xs,ys,h,u,v⟩
      exact ⟨rfl,ys,xs,h,v,u⟩

theorem trace_inside (i : Fin M.length) (p : Block.Phase c.base) (a b t : Nat) :
    Trace c M initial (pose (M.get i).side (.inside i p) a b t) ↔
    Payload c M initial i p a b t := by
  simp only [Trace,pose]
  cases (M.get i).side <;> rfl

theorem trace_encode (x : Config Q A) :
    Trace c M initial (encode c M x) ↔ Run M initial x := by
  obtain ⟨q,xs,ys⟩ := x
  constructor
  · rintro ⟨_,us,vs,h,u,v⟩
    obtain rfl : us = xs := c.injective u
    obtain rfl : vs = ys := c.injective v
    exact h
  · exact fun h => ⟨rfl,xs,ys,h,rfl,rfl⟩

end JCA.Stacks
