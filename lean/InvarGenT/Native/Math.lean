import InvarGenT.Native.Criterion

namespace InvarGenT.Native
open Runtime
variable {V : Type} {heap : Heap V} {calls : Calls V} {w : Nat}
  {foreign : Name → V} {ρ δ : Store V} {e f : Expr} {program : List Item}

/-- In the mathematical semantics an operation needs a wider word
    when both operands have values but the result is out of range. -/
inductive Wider (w : Nat) (heap : Heap V) (calls : Calls V) : Store V → Expr → Prop where
  | add {ρ a b u v m n} :
      Eval heap calls ρ a u → Eval heap calls ρ b v →
      heap u = .integer m → heap v = .integer n → ¬ Fits w (m+n) →
      Wider w heap calls ρ (.add a b)
  | scale {ρ a u k m} :
      Eval heap calls ρ a u → heap u = .integer m → ¬ Fits w (k*m) →
      Wider w heap calls ρ (.scale k a)

theorem wider_iff (rep : Represented w heap) :
    Overflow ⟨w,false⟩ heap calls ρ e ↔ Wider w heap calls ρ e := by
  constructor
  · intro bad
    cases bad with
    | add l r hl hr h => exact .add l.clean r.clean hl hr h
    | scale l hl h => exact .scale l.clean hl h
  · intro bad
    cases bad with
    | add l r hl hr h => exact .add ((exact_iff rep).mpr l) ((exact_iff rep).mpr r) hl hr h
    | scale l hl h => exact .scale ((exact_iff rep).mpr l) hl h

theorem passed_iff (rep : Represented w heap) :
    Pass ⟨w,false⟩ heap calls ρ e f ↔ Passed heap calls ρ e f := by
  simp only [Pass,Passed,exact_iff rep]

theorem visit_iff (rep : Represented w heap) :
    Step ⟨w,false⟩ heap calls ρ e δ f ↔ Visit heap calls ρ e δ f := by
  constructor
  · intro step
    cases step with
    | direct d => exact .direct d
    | opening er m => exact .opening er.clean m
    | recBody b => exact .recBody b
    | arm i ef ea h m v => exact .arm i ef.clean ea.clean h m (by simpa only [passed_iff rep] using v)
  · intro step
    cases step with
    | direct d => exact .direct d
    | opening er m => exact .opening ((exact_iff rep).mpr er) m
    | recBody b => exact .recBody b
    | arm i ef ea h m v =>
      exact .arm i ((exact_iff rep).mpr ef) ((exact_iff rep).mpr ea) h m
        (by simpa only [passed_iff rep] using v)

theorem reaches_iff (rep : Represented w heap) :
    Path ⟨w,false⟩ heap calls ρ e δ f ↔ Reaches heap calls ρ e δ f := by
  constructor
  · intro path
    induction path with
    | here => exact .here
    | next _ step ih => exact .next ih ((visit_iff rep).mp step)
  · intro path
    induction path with
    | here => exact .here
    | next _ step ih => exact .next ih ((visit_iff rep).mpr step)

theorem load_iff {i} (rep : Represented w heap) :
    Load ⟨w,false⟩ heap calls foreign ρ i δ ↔ Install heap calls foreign ρ i δ := by
  constructor
  · intro step
    cases step with
    | prim => exact .prim
    | recursive b => exact .recursive b
    | define er m => exact .define er.clean m
  · intro step
    cases step with
    | prim => exact .prim
    | recursive b => exact .recursive b
    | define er m => exact .define ((exact_iff rep).mpr er) m

theorem focus_iff (rep : Represented w heap) :
    Start ⟨w,false⟩ heap calls foreign ρ program δ e ↔ Focus heap calls foreign ρ program δ e := by
  constructor
  · intro start
    induction start with
    | definition => exact .definition
    | test b m => exact .test b m
    | later step _ ih => exact .later ((load_iff rep).mp step) ih
  · intro start
    induction start with
    | definition => exact .definition
    | test b m => exact .test b m
    | later step _ ih => exact .later ((load_iff rep).mpr step) ih

/-- A represented heap may have no address for a mathematical result
    that needs a wider word. The last operation asks only for inputs. -/
theorem math_criterion (rep : Represented w heap) :
    (∀ δ e η f, Focus heap calls foreign ρ program δ e →
        Reaches heap calls δ e η f → ¬ Wider w heap calls η f) ↔
    (∀ δ e η f, Start ⟨w,true⟩ heap calls foreign ρ program δ e →
        Path ⟨w,true⟩ heap calls δ e η f → ¬ Overflow ⟨w,true⟩ heap calls η f) := by
  rw [← criterion]
  simp only [NoOverflow,Clear,focus_iff rep,reaches_iff rep,wider_iff rep]
  exact ⟨fun h δ e start η f => h δ e η f start,fun h δ e η f start => h δ e start η f⟩

end InvarGenT.Native
