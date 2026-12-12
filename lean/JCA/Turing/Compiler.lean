import JCA.Turing.Command
import JCA.Turing.Machine

namespace JCA.Turing
open Stacks

/-- The main state stores only the machine state. Scan remembers the
    letter just read. Turn and resume complete a left move. -/
inductive State (Q A : Type)
  | main (q : Q)
  | scan (q : Q) (a : A)
  | turn (q : Q)
  | resume (q : Q) (a : A)
  | drainL
  | drainR
  | stop
  deriving DecidableEq, Repr

variable {Q A : Type}

def states (qs : Binary.Cover Q) (alphabet : Binary.Cover A) : Binary.Cover (State Q A) where
  items := [.drainL,.drainR,.stop] ++ qs.items.flatMap fun q =>
    [.main q,.turn q] ++ alphabet.items.flatMap fun a => [.scan q a,.resume q a]
  complete s := by
    cases s <;> simp [alphabet.complete,qs.complete]

def sweep : Command (State Q A) A := .test false .drainR (fun _ => .drainL)

def respond : Option (Q × A × Dir) → Command (State Q A) A
  | none => .stop
  | some (q,a,.left) => .push true a (.turn q)
  | some (q,a,.stay) => .push true a (.main q)
  | some (q,a,.right) => .push false a (.main q)

variable (M : Machine Q A)

/-- A missing transition branches directly to the shared drain.
    Its scan state can be left without outgoing edges. -/
def dispatch (q : Q) (a : A) : State Q A :=
  match M.next q a with
  | none => .drainL
  | some _ => .scan q a

def code : State Q A → Command (State Q A) A
  | .main q => .test true (dispatch M q M.blank) (dispatch M q)
  | .scan q a => respond (M.next q a)
  | .turn q => .test false (.resume q M.blank) (.resume q)
  | .resume q a => .push true a (.main q)
  | .drainL => sweep
  | .drainR => .test true .stop (fun _ => .drainR)
  | .stop => .stop

def compile (qs : Binary.Cover Q) (alphabet : Binary.Cover A) :
    List (Edge (State Q A) A) :=
  Command.program alphabet (states qs alphabet) (code M)

def pack (x : Window Q A) : Config (State Q A) A := ⟨.main x.state,x.left,x.right⟩

def start (w : List A) : Config (State Q A) A := ⟨.main M.initial,[],w⟩

def goal : Config (State Q A) A := ⟨.stop,[],[]⟩

variable (qs : Binary.Cover Q) (alphabet : Binary.Cover A)

theorem step_iff (x y : Config (State Q A) A) :
    Step (compile M qs alphabet) x y ↔ (code M x.state).exec x.left x.right = some y :=
  Command.program_step _ _ _ x y

theorem deterministic {x y z : Config (State Q A) A}
    (f : Step (compile M qs alphabet) x y)
    (g : Step (compile M qs alphabet) x z) : y = z :=
  Option.some.inj (((step_iff M qs alphabet x y).mp f).symm.trans
    ((step_iff M qs alphabet x z).mp g))

end JCA.Turing
