import InvarGenT.Progress.Decision

namespace InvarGenT.Progress.Decision
open Runtime Indexed Indexed.Sign

def install (ρ : Store Address) (d : Definition) :=
  ρ.push d.name (engine.recursive ρ d.name d.body.erase)

def localEnv (x : Int) :=
  Store.extend (Address.child (install (install blank sign) (client key) 3)) [(1,engine.integer x)]

def code := Expr.app (.var 0) (.var 1)
def given (y : Int) := engine.block packet.ctor (Fin.cases (engine.integer y) Fin.elim0)

/-- The residual call after reading the two arguments of each comparison. -/
def choose {V : Type} (pack : Int → Outcome V) (left right : Option Unit) : Outcome V :=
  let tryRow (result : Option Unit) (n) :=
    Outcome.first (n := 1) (fun _ => Outcome.value result) >>= fun
      | none => pack n >>= fun v => .value (some v)
      | some () => .value none
  Outcome.first (n := 2) (fun i =>
    if i.val = 0 then tryRow left (-1) else tryRow right 1) >>= fun
      | none => .unmatched
      | some v => .value v

theorem branches (x : Int) :
    engine.run 3 (localEnv x) code = .value (given (if x < 0 then -1 else 1)) ∧
    engine.run 2 (localEnv x) code = .cutoff := by
  let l : Option Unit := if x ≤ -1 then none else some ()
  let r : Option Unit := if 0 ≤ x then none else some ()
  have enough : engine.run 3 (localEnv x) code = choose (fun n => .value (given n)) l r := rfl
  have short : engine.run 2 (localEnv x) code = choose (fun _ => .cutoff) l r := rfl
  rw [enough,short]
  unfold l r
  by_cases neg : x < 0
  · rw [if_pos neg,if_pos (show x ≤ -1 by omega)]
    exact ⟨rfl,rfl⟩
  · rw [if_neg neg,if_neg (show ¬ x ≤ -1 by omega),if_pos (show 0 ≤ x by omega)]
    exact ⟨rfl,rfl⟩

def resume {V : Type} (openValue : Outcome V) :=
  Outcome.first (n := 1) (fun _ => openValue >>= fun v => .value (some v)) >>= fun
    | none => .unmatched
    | some v => .value v

theorem thresholds (x : Int) (choice : Key) :
    engine.run 7 blank (test x choice).program = .value (engine.integer 0) ∧
    engine.run 6 blank (test x choice).program = .cutoff := by
  have enough : engine.run 7 blank (test x choice).program =
      resume (engine.run 4 (localEnv x) openPacket.erase) := rfl
  have short : engine.run 6 blank (test x choice).program =
      resume (engine.run 3 (localEnv x) openPacket.erase) := rfl
  rw [enough,short]
  have expr : openPacket.erase = Expr.letIn (packet.pattern (fun _ => 2)) code
      (.assertLe (.lit (-1)) (.var 2) (.assertLe (.var 2) (.lit 1) (.lit 0))) := rfl
  rw [expr,Machine.run,Machine.step,(branches x).1]
  constructor
  · split <;> rfl
  · rw [Machine.run,Machine.step,(branches x).2]
    rfl

theorem exact_run (x : Int) (choice : Key) (d : Nat) :
    engine.run d blank (test x choice).program =
      if d < 7 then .cutoff else .value (engine.integer 0) := by
  split
  · have h := engine.run_refines (show d ≤ 6 by omega) blank (test x choice).program
    rw [(thresholds x choice).2] at h
    exact h.elim id id
  · have h := engine.run_refines (show 7 ≤ d by omega) blank (test x choice).program
    rw [(thresholds x choice).1] at h
    exact (h.resolve_left (by intro h; cases h)).symm

end InvarGenT.Progress.Decision
