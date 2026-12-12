import JCA.Programs.Word

namespace JCA.Programs.Fixed
open Binary BinaryJCA.OneConstant

/-- Exactly one position, on a path of left and right turns. Siblings
    are fixed terms and may contain ordinary constructor parameters. -/
inductive Context (X : Type)
  | here
  | left (inner : Context X) (sibling : Bin X)
  | right (sibling : Bin X) (inner : Context X)

namespace Context
variable {S X : Type}

def fill : Context X → Bin X → Bin X
  | .here, t => t
  | .left p u,t => .fork (p.fill t) u
  | .right u p,t => .fork u (p.fill t)

def macroHead (k : Nat) (p : Context X) (xs : List (Bin X)) :=
  right (label k) (left (right generator p) (pack xs))

theorem macro_fill (k : Nat) (p : Context X) (xs : List (Bin X)) (t : Bin X) :
    (macroHead k p xs).fill t = makeMacro k (p.fill t :: xs) := rfl

def wrappers (start : Nat) : Nat → Context X → Context X
  | 0,p => p
  | n+1,p => macroHead start (wrappers (start+1) n p) []

theorem wrappers_fill (start n : Nat) (p : Context X) (t : Bin X) :
    (wrappers start n p).fill t = wrap start n (p.fill t) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih => rw [wrappers,macro_fill,ih,wrap]

def first (L : Layout S) (g : S) (p : Context X) (xs : List (Bin X)) :=
  wrappers 0 L.m (macroHead (L.tag g) p xs)

theorem first_fill (L : Layout S) (g : S) (p : Context X) (xs : List (Bin X)) (t : Bin X) :
    (first L g p xs).fill t = suffix L 0 g (p.fill t :: xs) := by
  rw [first,wrappers_fill,macro_fill,suffix,Nat.sub_zero]

/-- Write out the same path directly in the ranked type signature. -/
def fork (l r : Signature.Term X) : Signature.Term X :=
  .node true (fun j => if j.val = 0 then l else r)

def write : Context X → Signature.T → Signature.Term X
  | .here,t => Pattern.lift t
  | .left p u,t => fork (p.write t) (Signature.embed u)
  | .right u p,t => fork (Signature.embed u) (p.write t)

theorem fill_ground (p : Context X) (t : Raw) :
    Signature.embed (p.fill (constTree t)) = p.write (Signature.ground t) := by
  induction p with
  | here =>
    rw [fill,write]
    induction t with
    | hole x => exact x.elim
    | a | b =>
      rw [constTree,BinaryJCA.Tree.sub,Signature.embed,Signature.ground,Signature.atom,Pattern.lift]
      congr 1; funext j; exact nomatch j
    | fork l r hl hr =>
      rw [constTree,BinaryJCA.Tree.sub,Signature.embed,Signature.ground,Signature.pair,Pattern.lift]
      congr 1; funext j; split <;> assumption
  | left p u h | right u p h => rw [fill,write,Signature.embed,h]; rfl

theorem write_inj (p : Context X) {x y : Signature.T}
    (h : p.write x = p.write y) : x = y := by
  induction p with
  | here =>
    have eq := congrArg (Pattern.eval (fun _ => Signature.atom)) h
    simpa only [write,Pattern.eval_lift] using eq
  | left p u ih =>
    apply ih
    exact congrFun (eq_of_heq (Pattern.node.inj h).2) ⟨0,by decide⟩
  | right u p ih =>
    apply ih
    exact congrFun (eq_of_heq (Pattern.node.inj h).2) ⟨1,by decide⟩

end Context
end JCA.Programs.Fixed
