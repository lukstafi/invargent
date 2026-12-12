import JCA.Repeated.Lower

/- Deterministic counter programs. A halt instruction accepts with
   arbitrary final counters. The auxiliary control state then clears
   them before reaching the single designated stop configuration. -/
namespace JCA.Repeated
open Binary

inductive Instruction (Q : Type) where
  | halt
  | incL (next : Q)
  | incR (next : Q)
  | testL (zero positive : Q)
  | testR (zero positive : Q)

structure Program (Q : Type) where
  code : Q → Instruction Q
  entry : Q

variable {Q : Type}

def Instruction.next : Instruction Q → Nat → Nat → Option (Config Q)
  | .halt, _, _ => none
  | .incL q, n, m => some ⟨q,n+1,m⟩
  | .incR q, n, m => some ⟨q,n,m+1⟩
  | .testL q _, 0, m => some ⟨q,0,m⟩
  | .testL _ q, n+1, m => some ⟨q,n,m⟩
  | .testR q _, n, 0 => some ⟨q,n,0⟩
  | .testR _ q, n, m+1 => some ⟨q,n,m⟩

def Instruction.edges (q : Q) : Instruction Q → List (Command (Option Q))
  | .halt => [⟨some q,none,.hold,.hold⟩]
  | .incL v => [⟨some q,some v,.inc,.hold⟩]
  | .incR v => [⟨some q,some v,.hold,.inc⟩]
  | .testL z p => [⟨some q,some z,.zero,.hold⟩,⟨some q,some p,.dec,.hold⟩]
  | .testR z p => [⟨some q,some z,.hold,.zero⟩,⟨some q,some p,.hold,.dec⟩]

namespace Program
variable (F : Program Q)

def next (v : Config Q) := (F.code v.state).next v.left v.right

inductive Halts : Config Q → Prop
  | done {v} : F.next v = none → Halts v
  | more {v w} : F.next v = some w → Halts w → Halts v

def Accepts (n : Nat) := F.Halts ⟨F.entry,n,0⟩

/-- Executable, increasing time bound. A failed run says only that a
    halt was not observed within that many transitions. -/
def stops : Nat → Config Q → Bool
  | 0, v => (F.next v).isNone
  | k+1, v => match F.next v with
    | none => true
    | some w => stops k w

theorem halts_iff (v : Config Q) : F.Halts v ↔ ∃ k, F.stops k v = true := by
  constructor
  · intro h
    induction h with
    | done hit => exact ⟨0,by simp [stops,hit]⟩
    | more step _ ih =>
      obtain ⟨k,hit⟩ := ih
      exact ⟨k+1,by simp [stops,step,hit]⟩
  · rintro ⟨k,hit⟩
    induction k generalizing v with
    | zero => exact .done (by simpa [stops] using hit)
    | succ k ih =>
      cases eq : F.next v with
      | none => exact .done eq
      | some w => exact .more eq (ih w (by simpa [stops,eq] using hit))

def clear (n m : Nat) : Config (Option Q) := ⟨none,n,m⟩
def enter (v : Config Q) : Config (Option Q) := ⟨some v.state,v.left,v.right⟩

def after (n m : Nat) (w : Option (Config Q)) := w.elim (clear n m) enter

def cleanup : List (Command (Option Q)) :=
  [⟨none,none,.dec,.hold⟩,⟨none,none,.zero,.dec⟩]

variable (qs : Cover Q)

def compile : Machine (Option Q) where
  code := cleanup ++ qs.items.flatMap (fun q => (F.code q).edges q)
  stop := clear 0 0

theorem cleaned (n m : Nat) : (F.compile qs).Runs (clear n m) := by
  induction n with
  | zero =>
    induction m with
    | zero => exact .done
    | succ m ih =>
      exact .step (c := ⟨none,none,.zero,.dec⟩) (n := 0) (m := m)
        (by simp [compile,cleanup]) (by simp [Command.Enabled,Act.Allows]) ih
  | succ n ih =>
    exact .step (c := ⟨none,none,.dec,.hold⟩) (n := n) (m := m)
      (by simp [compile,cleanup]) (by simp [Command.Enabled,Act.Allows]) ih

end Program
end JCA.Repeated
