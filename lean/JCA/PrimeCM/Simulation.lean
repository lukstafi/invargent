import JCA.PrimeCM.Divide
import JCA.PrimeCM.Numbers

namespace JCA.PrimeCM

variable {Q : Type}

def encode (x : Counter.Config Q) : Repeated.Config (State Q) :=
  ⟨.main x.state,pack x.a x.b x.c,0⟩

variable (P : Program Q) (u : Q) {x y : Counter.Config Q}

theorem finish (h : P.next x = none) : (compile P u).next (encode x) = none := by
  obtain ⟨s,a,b,c⟩ := x
  simp only [Program.next] at h
  cases pc : P.code s <;> rw [pc] at h
  · simp [Repeated.Program.next,compile,code,pc,dispatch,encode,Repeated.Instruction.next]
  all_goals simp [Instruction.next] at h
  all_goals split at h <;> contradiction

theorem simulate (h : P.next x = some y) :
    ∃ w, (compile P u).next (encode x) = some w ∧ Flow (compile P u) w (encode y) := by
  obtain ⟨s,a,b,c⟩ := x
  simp only [Program.next] at h
  cases pc : P.code s <;> rw [pc] at h
  case halt => contradiction
  case incA q =>
    cases h
    simp only [encode,incA]
    refine ⟨_,?_,multiply P u 2 q (pack a b c)⟩
    simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next] <;> rfl
  case testA z p =>
    cases a with
    | zero =>
      cases h
      refine ⟨_,?_,remainder P u 2 z p (pack 0 b c) (by decide) (zeroA b c)⟩
      simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next,encode]
    | succ a =>
      cases h
      simp only [encode,incA]
      refine ⟨_,?_,quotient P u 2 z p (pack a b c) (by decide)⟩
      simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next] <;> rfl
  case incB q =>
    cases h
    simp only [encode,incB]
    refine ⟨_,?_,multiply P u 3 q (pack a b c)⟩
    simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next] <;> rfl
  case testB z p =>
    cases b with
    | zero =>
      cases h
      refine ⟨_,?_,remainder P u 3 z p (pack a 0 c) (by decide) (zeroB a c)⟩
      simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next,encode]
    | succ b =>
      cases h
      simp only [encode,incB]
      refine ⟨_,?_,quotient P u 3 z p (pack a b c) (by decide)⟩
      simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next] <;> rfl
  case incC q =>
    cases h
    simp only [encode,incC]
    refine ⟨_,?_,multiply P u 5 q (pack a b c)⟩
    simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next] <;> rfl
  case testC z p =>
    cases c with
    | zero =>
      cases h
      refine ⟨_,?_,remainder P u 5 z p (pack a b 0) (by decide) (zeroC a b)⟩
      simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next,encode]
    | succ c =>
      cases h
      simp only [encode,incC]
      refine ⟨_,?_,quotient P u 5 z p (pack a b c) (by decide)⟩
      simp [Repeated.Program.next,compile,code,pc,dispatch,jump,Repeated.Instruction.next] <;> rfl

end JCA.PrimeCM
