import JCA.Thesis.Query

namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {L : Language S} {Y V : S → Type}
    [DecidableEq S] [DecidableEq K] [DecidableEq X]

def Accepted (M : Model L V) : Option (Batch L) → Prop
  | none => False
  | some b => b.Positive M

def Formula.types (D : Formula F L X Y) : Equations F (Expr L Y) X :=
  D.filterMap Conjunct.types?

namespace Scope

variable (c : Scope X Y) (M : Model L V)
    (D C : Formula F L X Y)

local instance typeDecidableInput : DecidablePred c.q.types.input := c.typeDec

/-- A positive prefix game requires one closed query per side sort.
    Structural failure gives no batch of calls. -/
def positive : Option (Batch L) :=
  match D.types.solve with
  | none => none
  | some d =>
    if c.q.checkFresh d.pat c.types then
      some (fun s => c.closedCall d.pat s (D.purePart d.guard s))
    else none

/-- A branch shares the same solution between its guard and conclusion.
    In the conclusion the residual holes are rigid. -/
def strict : Option (Batch L) :=
  match D.types.solve with
  | none => none
  | some d =>
    match (C.types.subst (fun _ => id) d.pat).scan.rigid with
    | none => none
    | some j => some (fun s => c.strictCall s (D.purePart d.guard s) (C.purePart j s))

theorem positive_iff (many : Ty.Diverse F V) (init : ∀ s, V s) :
    Accepted M (c.positive D) ↔ c.q.Wins (D.Holds M) := by
  have eq : D.Holds M = (D.matrix M).Holds M.read :=
    funext (fun _ => propext (Formula.matrix_iff M).symm)
  rw [eq,(D.matrix M).positive M.read c.q many (fun s _ => init s)]
  change _ ↔ ∃ d, D.types.solve = some d ∧ _
  unfold positive
  cases D.types.solve with
  | none => simp [Accepted]
  | some d =>
    simp only [Option.some.injEq,exists_eq_left']
    split
    · rename_i h
      have fresh := (c.q.checkFresh_spec d.pat c.allTypes).mp h
      exact ⟨fun yes => ⟨fresh,fun s => (c.closedCall_iff M _ s (init s)).mp (yes s)⟩,
        fun ok s => (c.closedCall_iff M _ s (init s)).mpr (ok.2 s)⟩
    · rename_i h
      exact ⟨False.elim,fun ok => h ((c.q.checkFresh_spec d.pat c.allTypes).mpr ok.1)⟩

theorem strict_iff (many : Ty.Diverse F V) :
    Accepted M (c.strict D C) ↔ Live (D.Holds M) (C.Holds M) := by
  have eq (A : Formula F L X Y) : A.Holds M = (A.matrix M).Holds M.read :=
    funext (fun _ => propext (Formula.matrix_iff M).symm)
  rw [eq D,eq C,(D.matrix M).strict M.read (C.matrix M) many]
  cases e : D.types.solve with
  | none =>
    have h : (D.matrix M).types.solve = none := e
    simp [strict,e,h,Accepted]
  | some d =>
    have h : (D.matrix M).types.solve = some d := e
    cases t : (C.types.subst (fun _ => id) d.pat).scan.rigid with
    | none =>
      have k : (C.matrix M).residual d = none := t
      simp [strict,e,t,h,k,Accepted]
    | some j =>
      have k : (C.matrix M).residual d = some j := t
      simp only [strict,e,t,h,Option.some.injEq]
      have localEq (s : S) :
          (c.strictCall s (D.purePart d.guard s) (C.purePart j s)).Positive M ↔
            Live ((D.matrix M).side.withGuards M.read d.guard s)
              ((C.matrix M).side.withGuards M.read j s) := by
        have p (A : Formula F L X Y) (g : Guards (Expr L Y)) :
            (A.purePart g s).Holds M = (A.matrix M).side.withGuards M.read g s :=
          funext (fun _ => propext (Formula.purePart_iff M))
        rw [c.strictCall_iff,p,p]
      constructor
      · intro yes; exact ⟨d,j,rfl,k,fun s => (localEq s).mp (yes s)⟩
      · rintro ⟨_,j',rfl,hj,ok⟩ s
        cases Option.some.inj (k.symm.trans hj)
        exact (localEq s).mpr (ok s)

end Scope
end JCA.Thesis
