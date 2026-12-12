import JCA.Counter.Machine

namespace JCA.PrimeCM

inductive Instruction (Q : Type) where
  | halt
  | incA (next : Q)
  | incB (next : Q)
  | incC (next : Q)
  | testA (zero positive : Q)
  | testB (zero positive : Q)
  | testC (zero positive : Q)

structure Program (Q : Type) where
  code : Q → Instruction Q

variable {Q : Type}

def Instruction.next : Instruction Q → Nat → Nat → Nat → Option (Counter.Config Q)
  | .halt, _, _, _ => none
  | .incA q, a, b, c => some ⟨q,a+1,b,c⟩
  | .incB q, a, b, c => some ⟨q,a,b+1,c⟩
  | .incC q, a, b, c => some ⟨q,a,b,c+1⟩
  | .testA q _, 0, b, c => some ⟨q,0,b,c⟩
  | .testA _ q, a+1, b, c => some ⟨q,a,b,c⟩
  | .testB q _, a, 0, c => some ⟨q,a,0,c⟩
  | .testB _ q, a, b+1, c => some ⟨q,a,b,c⟩
  | .testC q _, a, b, 0 => some ⟨q,a,b,0⟩
  | .testC _ q, a, b, c+1 => some ⟨q,a,b,c⟩

namespace Program
variable (p : Program Q)

def next (v : Counter.Config Q) := (p.code v.state).next v.a v.b v.c

inductive Halts : Counter.Config Q → Prop
  | done {v} : p.next v = none → Halts v
  | more {v w} : p.next v = some w → Halts w → Halts v

end Program
end JCA.PrimeCM
