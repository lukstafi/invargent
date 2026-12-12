import JCA.PurePin.Solve
import JCA.PurePin.Reduction
import JCA.Partition.Controls

namespace JCA.PurePin.Controls
open GroundPin renaming Alphabet → Kit
variable {S : Type} {rank : S → Nat}

/-- One premise equality and one conclusion equality on separate pairs. -/
inductive Port where
  | preL | preR | postL | postR
deriving DecidableEq, Repr
open Port

def D : Edges Port := [(preL,preR)]
def C : Edges Port := [(postL,postR)]
def xs := [preL,preR,postL,postR]

theorem all (x : Port) : x ∈ xs := by cases x <;> simp [xs]

def heights (p q u v : Nat) : Port → Nat
  | preL => p
  | preR => q
  | postL => u
  | postR => v

theorem ends (f : Port → Nat) :
    Forces D C f ↔
      f postL = f postR ∨
      (f postL = f preL ∧ f postR = f preR) ∨
      (f postL = f preR ∧ f postR = f preL) := by
  rw [test]
  simp only [endpoints,D,C,List.map_cons,List.map_nil,Equal,List.forall_mem_singleton,
    Monadic.classes,Function.comp_apply,id_eq]
  split <;> split <;> omega

/-- For two disjoint edges the conclusion's gap must be zero or must
    equal the premise's gap up to orientation. Every such gap works. -/
theorem gap (A : Kit rank) (p q u v : Nat) :
    Problem A D C (heights p q u v) ↔
      u = v ∨ p + v = q + u ∨ p + u = q + v := by
  rw [criterion A all]
  constructor
  · rintro ⟨s,d,c,force⟩
    rw [ends] at force
    simp only [D,C,Equal,List.forall_mem_singleton,label,heights] at d c force
    omega
  · rintro (e | e | e)
    · exact ⟨fun _ => 0,fun _ _ => rfl,fun _ _ => rfl,
        (ends _).mpr (.inl (by simp [label,heights,e]))⟩
    · refine ⟨heights u u p p,by simp [D,Equal,heights],by simp [C,Equal,heights],?_⟩
      rw [ends]
      simp only [heights,label]
      omega
    · refine ⟨heights v v p p,by simp [D,Equal,heights],by simp [C,Equal,heights],?_⟩
      rw [ends]
      simp only [heights,label]
      omega

/-- Read translations in premise order followed by conclusion order. -/
def run (h : Port → Nat) := (solve xs D C h).map fun s => xs.map s

theorem searches :
    run (heights 0 1 1 2) = some [1,1,0,0] ∧
    run (heights 0 1 3 2) = some [2,2,0,0] ∧
    run (heights 0 0 0 0) = some [0,0,0,0] ∧
    run (heights 0 1 0 2) = none := by decide

/-- Connectivity alone would accept these spurious solutions. The first
    stretches the premise edge, the second collapses the conclusion. -/
theorem reject_distortion :
    let h := heights 0 1 0 2
    let stretch := heights 0 1 0 0
    let collapse := heights 0 0 2 0
    connected D C (label h stretch) = true ∧ check D C h stretch = false ∧
    connected D C (label h collapse) = true ∧ check D C h collapse = false := by decide

theorem alignment : solve xs D C (heights 0 1 1 2) = some (heights 1 1 0 0) := by
  obtain ⟨s,hit,values⟩ := Option.map_eq_some'.mp searches.1
  have eq : s = heights 1 1 0 0 := by
    simp [xs] at values
    funext x
    cases x <;> simp [heights,values]
  rw [hit,eq]

def answer (A : Kit rank) := graph xs (plan A (heights 0 1 1 2) (heights 1 1 0 0))

theorem emitted (A : Kit rank) :
    emit xs D C (heights 0 1 1 2) A = some (answer A) := by
  rw [emit,alignment]; rfl

theorem verified (A : Kit rank) :
    LinearExamples.Ordinary (terms rank D) (terms rank C) (projects (answer A)) ∧
    LinearExamples.Covers [sample A (heights 0 1 1 2)] (projects (answer A)) :=
  emit_sound xs D C _ all A (emitted A)

theorem rejected (A : Kit rank) :
    ¬ Problem A D C (heights 0 1 0 2) := by
  rw [gap]
  decide

def arity (g : Bool) := if g then 2 else 0
def binary : Kit arity := ⟨false,rfl,true,⟨0,by decide⟩⟩

def names (h : Port → Nat) :=
  (emit xs D C h binary).map fun es => es.map fun e => (e.lhs.vars,e.rhs.vars)

/-- Check the actual equations. The translation shares one parameter
    between the left coordinates and another between the right ones. -/
theorem equation_names :
    names (heights 0 1 1 2) = some
      [([.inl preL],[.inr 1]),([.inl preR],[.inr 2]),
       ([.inl postL],[.inr 1]),([.inl postR],[.inr 2])] ∧
    names (heights 0 1 0 2) = none := by constructor <;> rfl

namespace Chain

def d : Edges (Fin 6) := [(0,1),(2,3)]
def c : Edges (Fin 6) := [(4,5)]
def h (x : Fin 6) : Nat := [0,1,0,1,0,2][x.val]'x.isLt

def run := (solve (Partition.names 6) d c h).map fun s => (Partition.names 6).map s

/-- Each premise edge has length one. To connect the endpoints of
    the conclusion at distance two, both edges have to contribute. -/
theorem two_steps :
    run = some [0,0,1,1,0,0] ∧
    (solve (Partition.names 6) d.tail c h).isSome = false ∧
    (solve (Partition.names 6) (d.take 1) c h).isSome = false := by decide

end Chain

open Partition.Controls

/-- The two reductions agree on the inputs from the prefix construction,
    even when the answer language allows a branching symbol. -/
theorem examples (A : Kit rank) :
    GroundPin.question A yes ∧ ¬ GroundPin.question A no ∧
    Blocks.question yes A ∧ ¬ Blocks.question no A := by
  have pos := inputs_valid.1.iff_feasible.mpr ⟨_,split_yes⟩
  have neg := mt inputs_valid.2.iff_feasible.mp unsplit
  exact ⟨(GroundPin.reduction inputs_valid.1 A).mpr pos,
    mt (GroundPin.reduction inputs_valid.2 A).mp neg,
    (Blocks.reduction A inputs_valid.1).mpr pos,mt (Blocks.reduction A inputs_valid.2).mp neg⟩

end JCA.PurePin.Controls
