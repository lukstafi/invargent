import InvarGenT.Shared.Staged
import InvarGenT.Applications

namespace InvarGenT.Runtime.Shared.Run

inductive Addr where
  | num (n : Int)
  | nat (i : Nat)
  | packet (r : Int)
  | fn
  | partialAt (n : Int)
  | guard (n : Int) (i : Nat) (r : Int)

def store : Store Addr := fun _ => .fn
def recEnv := store.push 0 .fn
def sized (n) := recEnv.extend [(1,Addr.num n)]
def recStep (n i) := (sized n).extend [(2,Addr.nat i)]
def guardEnv (n i r) := (recStep n i).extend [(3,Addr.num r)]

variable (d : Run)

def heap : Heap Addr
  | .num v => .integer v
  | .nat 0 => .block zero Fin.elim0
  | .nat (i+1) => .block succ fun _ => .nat i
  | .packet v => .block d.family.ctor fun _ => .num v
  | .fn => .closure recEnv d.rhs
  | .partialAt n => .closure (sized n) d.inner
  | .guard n i r => .closure (guardEnv n i r) d.inspect

def noCalls : Calls Addr := fun _ _ _ => False
def noExt : External := fun _ _ _ => False
def emptyEnv : Env := fun _ _ => False
def weak : Invariant := fun _ => True

def numeral : Nat → Expr
  | 0 => z
  | i+1 => next (numeral i)

theorem numeral_typed {Γ inv mode c} (i : Nat) : Judgment inv mode c Γ (numeral i) depth := by
  induction i generalizing c with
  | zero => exact .ctor (k := zero) () () trivial (fun j => Fin.elim0 j)
  | succ _ ih => exact .ctor (k := succ) () () trivial (fun _ => ih)

theorem numeral_eval (ρ : Store Addr) (i : Nat) :
    Eval d.heap noCalls ρ (numeral i) (.nat i) := by
  induction i with
  | zero => exact .block (k := zero) (ws := Fin.elim0) (fun j => Fin.elim0 j) rfl
  | succ i ih => exact .block (k := succ) (ws := fun _ => Addr.nat i) (fun _ => ih) rfl

theorem pack_eval (ρ : Store Addr) (r : Int) :
    Eval d.heap noCalls ρ (d.pack r) (.packet r) :=
  .block (k := d.family.ctor) (ws := fun _ => Addr.num r) (fun _ => .lit rfl) rfl

theorem retrieve (r : Int) :
    Matches d.heap (d.family.pat 3) (.packet r) [(3,.num r)] :=
  .block (k := d.family.ctor) (fields := fun _ => Addr.num r)
    (vs := fun _ => [(3,Addr.num r)]) rfl (fun _ => .bind ..)

theorem base_match : Matches d.heap zp (.nat 0) [] :=
  .block (k := zero) (fields := Fin.elim0) (vs := Fin.elim0) rfl (fun j => Fin.elim0 j)

theorem step_match (i : Nat) : Matches d.heap sp (.nat (i+1)) [(2,.nat i)] :=
  .block (k := succ) (fields := fun _ => Addr.nat i)
    (vs := fun _ => [(2,Addr.nat i)]) rfl (fun _ => .bind ..)

theorem first {ρ : Store Addr} {f a n}
    (func : Eval d.heap noCalls ρ f .fn)
    (size : Eval d.heap noCalls ρ a (.num n)) :
    Eval d.heap noCalls ρ (.app f a) (.partialAt n) := by
  have get : d.heap .fn = .closure recEnv d.rhs := rfl
  unfold rhs at get
  exact .unguarded 0 func size get (.bind 1 _) (.closure rfl)

end InvarGenT.Runtime.Shared.Run
