import JCA.Restricted.FlatSolver

namespace JCA.Restricted.Diagonal
open Programs Pattern

def rank : Option Bool → Nat
  | none => 2
  | some _ => 0

def symbols : Roster (Option Bool) :=
  ⟨[some false,some true,none],by rintro (_|(_|_)) <;> simp,by simp⟩

def lit {X} (i : Bool) : Pattern rank X := node (some i) fun j => nomatch j

def pair {X} (l r : Pattern rank X) : Pattern rank X :=
  node none fun j => if j.val = 0 then l else r

/-- At x = A require z = f(y,A), at x = B require z = f(y,B).
    The negative control swaps A and B in the requirements. -/
def sample (flip : Bool) : Program rank (Option Bool) where
  xs := symbols
  β _ := Bool
  γ _ := Unit
  beta _ := Core.binary
  gamma _ := ⟨[()],by simp,by simp⟩
  K i
    | none => lit i
    | some b => hole b
  U i
    | false => hole ()
    | true => pair (hole ()) (lit (i ^^ flip))

local instance (b i : Bool) : DecidableEq ((sample b).β i) :=
  inferInstanceAs (DecidableEq Bool)
local instance (b i : Bool) : DecidableEq ((sample b).γ i) :=
  inferInstanceAs (DecidableEq Unit)

def verdict (flip : Bool) := (Flat.solve (sample flip) symbols).isSome

#guard Flat.tests (sample false)
#guard Flat.tests (sample true)
#guard !independent (sample false)
#guard !pinned (sample false) false
#guard !pinned (sample false) true

#guard verdict false
#guard !verdict true

theorem verdict_iff (flip : Bool) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    verdict flip = true ↔ Core.Inhabits (sample flip) symbols Γ inv :=
  Flat.solve_iff _ _ ((Flat.tests_iff _).mp (by cases flip <;> decide)) Γ inv

end JCA.Restricted.Diagonal
