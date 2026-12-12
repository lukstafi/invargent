import JCA.Programs.Prefix

namespace JCA.Programs.Program
open Pattern

inductive Row where
  | fit (i : Bool)
  | body (i : Bool)

variable {S X Y : Type} {r : S → Nat} (P : Program r X)
abbrev Valuation := P.Id → P.Ty

noncomputable section

def var (v : P.Var) : P.Term P.Id := .hole (P.pos v)
def alpha (i : Bool) (x : X) := P.var (.alpha i x)
def betaVar (i : Bool) (y : P.β i) := P.var (.beta i y)
def gammaVar (i : Bool) (z : P.γ i) := P.var (.gamma i z)

/-- The fit rule introduces α′ with no constructor equation. The
    opening rule introduces fresh α,β together with the K equations. -/
def premise : Row → Constraint P.rank P.Id
  | .fit _ => []
  | .body i =>
    ⟨P.tag (P.alpha i), P.var .arg⟩ ::
      P.xs.items.map fun x => ⟨P.alpha i x, (P.extend.term (P.K i x)).sub (P.betaVar i)⟩

/-- The body passes w : Eᵢ(β) to Uᵢ and returns R. Use the complete
    field types in the equation before simplifying by injectivity. -/
def conclusion : Row → Constraint P.rank P.Id
  | .fit i => [⟨P.tag (fun x => P.var (.fit i x)), P.var .arg⟩]
  | .body i =>
    [⟨P.field i (P.betaVar i),
      P.field i (fun y => (P.extend.term (P.U i y)).sub (P.gammaVar i))⟩,
     ⟨P.result, P.var .ret⟩]

/-- Independent semantic clauses for checking and opening the pattern
    and for applying the consumer to the field. -/
def Fits (i : Bool) (v : P.Valuation) :=
  P.T (fun x => v (P.pos (.fit i x))) = v (P.pos .arg)

def Opens (i : Bool) (v : P.Valuation) :=
  P.T (fun x => v (P.pos (.alpha i x))) = v (P.pos .arg) ∧
  (fun x => v (P.pos (.alpha i x))) = P.introIndices i (fun y => v (P.pos (.beta i y)))

def Applies (i : Bool) (v : P.Valuation) :=
  P.useIndices i (fun z => v (P.pos (.gamma i z))) = (fun y => v (P.pos (.beta i y))) ∧
  v (P.pos .ret) = P.R

@[simp] theorem fit_true (i : Bool) (v : P.Valuation) :
    Holds (P.premise (.fit i)) v := by intro _ h; cases h

@[simp] theorem fit_iff (i : Bool) (v : P.Valuation) :
    Holds (P.conclusion (.fit i)) v ↔ P.Fits i v := by
  simp [conclusion,Holds,Fits,var,eval]

@[simp] theorem opens_iff (i : Bool) (v : P.Valuation) :
    Holds (P.premise (.body i)) v ↔ P.Opens i v := by
  simp only [premise,Holds,List.forall_mem_cons,List.forall_mem_map,tag_eval,
    alpha,var,eval,eval_sub,betaVar,Opens]
  apply and_congr_right
  intro _
  rw [funext_iff]
  simp [P.xs.complete,introIndices,var,eval]

@[simp] theorem applies_iff (i : Bool) (v : P.Valuation) :
    Holds (P.conclusion (.body i)) v ↔ P.Applies i v := by
  simp only [conclusion,Holds,List.forall_mem_cons,List.forall_mem_singleton,field_eval,
    gammaVar,var,eval,eval_sub,betaVar,result_eval,E_inj,Applies,useIndices]
  simp only [List.not_mem_nil,false_implies,implies_true,and_true]
  exact and_congr eq_comm eq_comm

/-- Each body premise is consistent before any answer is imposed. -/
theorem sat (row : Row) : ∃ v, Holds (P.premise row) v := by
  cases row with
  | fit i => exact ⟨fun _ => P.R,P.fit_true _ _⟩
  | body i =>
    let g := P.introIndices i (fun _ => P.R)
    let a : P.Var → P.Ty
      | .arg => P.T g
      | .alpha _ x => g x
      | _ => P.R
    refine ⟨fun j => a (P.name j),?_⟩
    simp only [P.opens_iff,Opens,name_pos]
    exact ⟨rfl,rfl⟩

/-- Conditional liveness as in thesis Definition 3.5. -/
def Solution {B : Type} (F : Constraint P.rank (P.Id ⊕ B)) :=
  Valid P.univ F ∧ ∀ j,
    ((∃ v, Holds (P.premise j) v) → ∃ v, projects F v ∧ Holds (P.premise j) v) ∧
    ∀ v, projects F v → Holds (P.premise j) v → Holds (P.conclusion j) v

theorem solution_iff {B : Type} (F : Constraint P.rank (P.Id ⊕ B)) :
    P.Solution F ↔ Valid P.univ F ∧ Answers P.premise P.conclusion (projects F) := by
  constructor
  · rintro ⟨valid,rows⟩
    exact ⟨valid,fun j => ⟨(rows j).1 (P.sat j),(rows j).2⟩⟩
  · rintro ⟨valid,rows⟩
    exact ⟨valid,fun j => ⟨fun _ => (rows j).1,(rows j).2⟩⟩

def Typable := ∃ (B : Type) (F : Constraint P.rank (P.Id ⊕ B)), P.Solution F

theorem live {B : Type} {F : Constraint P.rank (P.Id ⊕ B)} (ok : P.Solution F)
    (i : Bool) : ∃ v, projects F v ∧ P.Opens i v ∧ P.Applies i v := by
  obtain ⟨_,rows⟩ := (P.solution_iff F).mp ok
  obtain ⟨v,f,d⟩ := (rows (.body i)).1
  exact ⟨v,f,(P.opens_iff i v).mp d,(P.applies_iff i v).mp ((rows (.body i)).2 v f d)⟩

theorem typable_iff : P.Typable ↔ HasPrefixAnswer P.univ P.premise P.conclusion :=
  exists_congr fun _ => exists_congr (P.solution_iff)

end
end JCA.Programs.Program
