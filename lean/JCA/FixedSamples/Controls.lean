import JCA.FixedSamples.Examples
import JCA.FixedSamples.Quintic

namespace JCA.FixedSamples.Examples
open Pattern Constants LinearExamples

def report (es : Samples rank (Fin 2) Unit) (D C : Constraint rank (Fin 2)) :=
  let (result,ticks) := run only a symbols variables D C es
  (match result with
    | .nonlinear => "nonlinear"
    | .impossible => "impossible"
    | .success eqs => s!"{eqs.length} equations", ticks)

example : guarded symbols variables [] colors [shared] = none := (guarded_none _ _ _ _ _ only).mpr repeated

example : guarded symbols variables [] equal [both] = some false := by
  rw [guarded,if_pos ((independent_iff only ..).mpr linear_both)]
  exact congrArg some (Bool.eq_false_iff.mpr (mt (solve_iff _ _ _ _ _ only a linear_both).mp violates))

example : ∃ E, (run only a symbols variables equal [] [both]).1 = .success E :=
  (run_iff ..).mpr ⟨linear_both,separate⟩

def row (x y z : Bool) (i : Fin 3) : Pattern rank Empty :=
  lift (atom (match i with | 0 => x | 1 => y | 2 => z) rfl)

def premise : Constraint rank (Fin 3) := [⟨.hole 0,.hole 1⟩]
def goal : Constraint rank (Fin 3) := [⟨.hole 1,.hole 2⟩]
def abc := row false true false
def bac := row true false false

theorem one_row {x y z : Bool} (copy : z = x ∨ z = y) :
    Plain premise goal [row x y z] := by
  obtain ⟨j,hj,eq⟩ : ∃ j : Fin 3, (j = 0 ∨ j = 1) ∧ row x y z 2 = row x y z j := by
    rcases copy with h|h
    · exact ⟨0,.inl rfl,by subst z; rfl⟩
    · exact ⟨1,.inr rfl,by subst z; rfl⟩
  let E : Constraint rank (Fin 3 ⊕ Empty) := [⟨.hole (.inl 2),.hole (.inl j)⟩]
  have project (g : Fin 3 → Tree rank) : projects E g ↔ g 2 = g j := by
    simp [projects,E,Holds,eval]
    exact ⟨fun h => h.elim fun _ e => e,fun e => ⟨Empty.elim,e⟩⟩
  refine ⟨Empty,E,fun _ => ⟨⟨fun _ => a,(project _).mpr rfl,by simp [premise,Holds,eval]⟩,?_⟩,?_⟩
  · intro g mem active
    have same : g 0 = g 1 := by simpa [premise,Holds,eval] using active
    have value := (project _).mp mem
    rcases hj with rfl|rfl <;> simp [goal,Holds,eval,value,same]
  · intro p mem
    obtain rfl := List.mem_singleton.mp mem
    let g := fun i => eval Empty.elim (row x y z i)
    exact ⟨g,(project _).mpr (congrArg (eval Empty.elim) eq),Empty.elim,fun _ => rfl⟩

example : Plain premise goal [abc] := one_row (.inl rfl)
example : Plain premise goal [bac] := one_row (.inr rfl)

/-- Both rows are inactive for x = y. The first allows z = x and
    the second allows z = y. Their pointwise disjunction is active
    and violates the goal. -/
theorem incompatible : ¬Plain premise goal [abc,bac] := by
  rintro ⟨B,E,ordinary,cover⟩
  obtain ⟨x,hx,ρ,ex⟩ := cover abc (.head _)
  obtain ⟨y,hy,σ,ey⟩ := cover bac (.tail _ (.head _))
  let join : Column Bool 1 → Bool := fun v => low v || high 0 v
  have fixed : Fixes join := by intro t; cases t <;> rfl
  let ys : Fin 1 → Fin 3 → Tree rank := fun _ => y
  let z := generate only (collect x ys) join
  have closure : projects E z := map_projects only hx (fun _ => hy) fixed
  have shape : z 0 = b ∧ z 1 = b ∧ z 2 = a := by
    simp only [z,generate,collect,ys,join,low,high,ex,ey,abc,bac,row,eval_lift,label_atom]
    exact ⟨rfl,rfl,rfl⟩
  have active : Holds premise z := by simp [premise,Holds,eval,shape]
  have forced := (ordinary ()).2 z closure active
  have bad : b = a := by simpa [goal,Holds,eval,shape] using forced
  exact Bool.false_ne_true (atom_inj bad.symm)

end JCA.FixedSamples.Examples
