import JCA.PrimeCM.Machine

namespace JCA.PrimeCM.Tape

variable {S : Type} (P : Program S)

inductive Trace : Counter.Config S → Counter.Config S → Prop
  | one {x y} : P.next x = some y → Trace x y
  | more {x y z} : P.next x = some y → Trace y z → Trace x z

inductive Time : Nat → Counter.Config S → Prop
  | done {x} : P.next x = none → Time 0 x
  | more {x y n} : P.next x = some y → Time n y → Time (n+1) x

variable {P} {x y z : Counter.Config S}

theorem Trace.trans (h : Trace P x y) (k : Trace P y z) : Trace P x z := by
  induction h with
  | one s => exact .more s k
  | more s _ ih => exact .more s (ih k)

theorem Trace.accept (h : Trace P x y) (k : P.Halts y) : P.Halts x := by
  induction h with
  | one s => exact .more s k
  | more s _ ih => exact .more s (ih k)

theorem timed (h : P.Halts x) : ∃ n, Time P n x := by
  induction h with
  | done hit => exact ⟨0,.done hit⟩
  | more s _ ih =>
    obtain ⟨n,t⟩ := ih
    exact ⟨n+1,.more s t⟩

theorem Time.advance {n} (h : Time P n x) (s : P.next x = some y) :
    ∃ m, m < n ∧ Time P m y := by
  cases h with
  | done k => rw [k] at s; contradiction
  | more k t =>
    rw [k] at s
    obtain rfl := Option.some.inj s
    exact ⟨_,Nat.lt_succ_self _,t⟩

theorem Trace.advance {n} (h : Trace P x y) (k : Time P n x) :
    ∃ m, m < n ∧ Time P m y := by
  induction h generalizing n with
  | one s => exact k.advance s
  | more s _ ih =>
    obtain ⟨l,lt,t⟩ := k.advance s
    obtain ⟨m,u,g⟩ := ih t
    exact ⟨m,Nat.lt_trans u lt,g⟩

end JCA.PrimeCM.Tape
