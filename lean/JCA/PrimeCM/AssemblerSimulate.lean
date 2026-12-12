import JCA.PrimeCM.AssemblerLayout

namespace JCA.PrimeCM.Assembler
open Repeated CM2

/-- A source step consumes one instruction if a decrement jumps.
    All other nonhalting cases consume three. -/
inductive Hop (M : Code) : Point → Point → Prop
  | jump {x y} : Step M x y → Hop M x y
  | fall {x y z w} : Step M x y → Step M y z → Step M z w → Hop M x w

variable {Q : Type} [DecidableEq Q] (p : Program Q) (qs : Binary.Cover Q)

theorem simulate {x y} (h : p.next x = some y) :
    Hop (compile p qs) (enter qs x) (enter qs y) := by
  obtain ⟨q,n,m⟩ := x
  have atq := location p qs q
  change (p.code q).next n m = some y at h
  cases eq : p.code q with
  | halt => simp [eq,Instruction.next] at h
  | incL u =>
    rw [eq] at atq h
    obtain rfl : (⟨u,n+1,m⟩ : Config Q) = y := Option.some.inj h
    exact .fall (.incL atq.1) (.incL atq.2.1) (.decL atq.2.2)
  | incR u =>
    rw [eq] at atq h
    obtain rfl : (⟨u,n,m+1⟩ : Config Q) = y := Option.some.inj h
    exact .fall (.incR atq.1) (.incL atq.2.1) (.decL atq.2.2)
  | testL z u =>
    rw [eq] at atq h
    cases n with
    | zero =>
      obtain rfl : (⟨z,0,m⟩ : Config Q) = y := Option.some.inj h
      exact .fall (.zeroL atq.1) (.incL atq.2.1) (.decL atq.2.2)
    | succ n =>
      obtain rfl : (⟨u,n,m⟩ : Config Q) = y := Option.some.inj h
      exact .jump (.decL atq.1)
  | testR z u =>
    rw [eq] at atq h
    cases m with
    | zero =>
      obtain rfl : (⟨z,n,0⟩ : Config Q) = y := Option.some.inj h
      exact .fall (.zeroR atq.1) (.incL atq.2.1) (.decL atq.2.2)
    | succ m =>
      obtain rfl : (⟨u,n,m⟩ : Config Q) = y := Option.some.inj h
      exact .jump (.decR atq.1)

/-- The explicit stop jumps just past the last block with the
    same pair of counter values. -/
theorem finish {x} (h : p.next x = none) :
    Terminates (compile p qs) (enter qs x) := by
  obtain ⟨q,n,m⟩ := x
  have atq := location p qs q
  change (p.code q).next n m = none at h
  have eq : p.code q = .halt := by
    cases e : p.code q <;> cases n <;> cases m <;> simp [e,Instruction.next] at h ⊢
  rw [eq] at atq
  refine ⟨⟨out qs,n,m⟩,.more (.incL atq.1) (.more (.decL atq.2.1) (.same _)),?_⟩
  exact List.getElem?_eq_none (Nat.le_of_eq (length p qs))

end JCA.PrimeCM.Assembler
