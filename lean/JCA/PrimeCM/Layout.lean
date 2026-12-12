import JCA.PrimeCM.Machine
import JCA.Repeated.Program

namespace JCA.PrimeCM
open Binary

abbrev Digit := Fin 6

inductive State (Q : Type)
  | main (q : Q)
  | drain (k : Digit) (q : Q)
  | send (k : Digit) (q : Q)
  | scale (k : Digit) (q : Q)
  | add (k : Digit) (q : Q) (j : Digit)
  | divide (k : Digit) (z p : Q) (r : Digit)
  | bump (k : Digit) (z p : Q)
  deriving DecidableEq

variable {Q : Type}
open State

def states (qs : Cover Q) : Cover (State Q) where
  items := qs.items.flatMap fun q => qs.items.flatMap fun p =>
    (List.finRange 6).flatMap fun k => (List.finRange 6).flatMap fun j =>
      [main q,drain k q,send k q,scale k q,add k q j,divide k q p j,bump k q p]
  complete x := by
    have h : ∃ q p k j, x ∈ [main q,drain k q,send k q,scale k q,add k q j,
        divide k q p j,bump k q p] := by
      cases x with
      | main q => exact ⟨q,q,0,0,by simp⟩
      | drain k q | send k q | scale k q => exact ⟨q,q,k,0,by simp⟩
      | add k q j => exact ⟨q,q,k,j,by simp⟩
      | divide k z p j => exact ⟨z,p,k,j,by simp⟩
      | bump k z p => exact ⟨z,p,k,0,by simp⟩
    obtain ⟨q,p,k,j,h⟩ := h
    exact List.mem_flatMap.mpr ⟨q,qs.complete _,List.mem_flatMap.mpr ⟨p,qs.complete _,
      List.mem_flatMap.mpr ⟨k,List.mem_ofFn.mpr ⟨k,rfl⟩,
      List.mem_flatMap.mpr ⟨j,List.mem_ofFn.mpr ⟨j,rfl⟩,h⟩⟩⟩⟩

def plus (k : Digit) (q : Q) (j : Digit) : State Q :=
  if j.val = 0 then scale k q else add k q j

def jump (s : State Q) : Repeated.Instruction (State Q) := .testR s s

def dispatch : Instruction Q → Repeated.Instruction (State Q)
  | .halt => .halt
  | .incA q => jump (drain 2 q)
  | .incB q => jump (drain 3 q)
  | .incC q => jump (drain 5 q)
  | .testA z p => jump (divide 2 z p 0)
  | .testB z p => jump (divide 3 z p 0)
  | .testC z p => jump (divide 5 z p 0)

def code (P : Program Q) : State Q → Repeated.Instruction (State Q)
  | main q => dispatch (P.code q)
  | drain k q => .testL (scale k q) (send k q)
  | send k q => .incR (drain k q)
  | scale k q => .testR (main q) (plus k q k)
  | add k q j => .incL (plus k q (j-1))
  | divide k z p r => .testL
      (if r.val = 0 then scale 1 p else plus k z r)
      (if r.val+1 = k.val then bump k z p else divide k z p (r+1))
  | bump k z p => .incR (divide k z p 0)

def compile (P : Program Q) (initial : Q) : Repeated.Program (State Q) :=
  ⟨code P,main initial⟩

end JCA.PrimeCM
