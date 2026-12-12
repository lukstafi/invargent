import JCA.Restricted.Dispatch

namespace JCA.Restricted.Controls
open Programs Pattern

/-- A, B and a unary symbol f. -/
def rank : Option Bool → Nat
  | none => 1
  | some _ => 0

def letters : Roster (Option Bool) :=
  ⟨[some false,some true,none],by rintro (_|(_|_)) <;> simp,by simp⟩

def lit {X} (i : Bool) : Pattern rank X := node (some i) (fun j => nomatch j)

def nest {X} (i : Bool) : Nat → Pattern rank X
  | 0 => lit i
  | n+1 => node none (fun _ => nest i n)

def unit : Roster Unit := ⟨[()],by simp,by simp⟩

/-- In the two cases x = A and x = B, ask for y = fⁿ(x).
    With flip set, ask for the opposite constant under fⁿ. -/
def closedCase (n : Nat) (flip : Bool) : Program rank Bool where
  xs := Core.binary
  β _ := Unit
  γ _ := Unit
  beta _ := unit
  gamma _ := unit
  K i j := if j then hole () else lit i
  U i _ := nest (i ^^ flip) n

/-- A third argument index z remains unconstrained in both cases.
    Neither composite is ground. -/
def openCase (n : Nat) (flip : Bool) : Program rank (Option Bool) where
  xs := letters
  β _ := Bool
  γ _ := Unit
  beta _ := Core.binary
  gamma _ := unit
  K i
    | some false => lit i
    | some true => hole false
    | none => hole true
  U i j := if j then hole () else nest (i ^^ flip) n

def tag {α} : Outcome α → Nat
  | .outside => 0
  | .no => 1
  | .yes _ => 2

local instance (n) (f) (i) : DecidableEq ((closedCase n f).β i) := inferInstanceAs (DecidableEq Unit)
local instance (n) (f) (i) : DecidableEq ((closedCase n f).γ i) := inferInstanceAs (DecidableEq Unit)
local instance (n) (f) (i) : DecidableEq ((openCase n f).β i) := inferInstanceAs (DecidableEq Bool)
local instance (n) (f) (i) : DecidableEq ((openCase n f).γ i) := inferInstanceAs (DecidableEq Unit)

def checkExact (n : Nat) (flip : Bool) :=
  let P := closedCase n flip
  (tag (run P),(greatest P (good P false)).isSome)

def checkOpen (n : Nat) (flip : Bool) :=
  let P := openCase n flip
  (classify P,independent P,tag (run P))

#guard checkExact 3 false == (2,true)
#guard checkExact 3 true == (1,false)
#guard checkOpen 4 false == (none,true,2)
#guard checkOpen 4 true == (none,true,1)

/-- A hidden field index has no occurrence in K. It can never be
    restricted to A by the domain. Sharing it in K instead takes the
    program outside this particular decision procedure. -/
def hidden (shared : Bool) : Program rank Bool where
  xs := Core.binary
  β _ := Bool
  γ _ := Unit
  beta _ := Core.binary
  gamma _ := unit
  K i j := if j || shared then hole false else lit i
  U _ j := if j then lit false else hole ()

local instance (b) (i) : DecidableEq ((hidden b).β i) := inferInstanceAs (DecidableEq Bool)
local instance (b) (i) : DecidableEq ((hidden b).γ i) := inferInstanceAs (DecidableEq Unit)

#guard tag (run (hidden false)) == 1
#guard tag (run (hidden true)) == 0

end JCA.Restricted.Controls
