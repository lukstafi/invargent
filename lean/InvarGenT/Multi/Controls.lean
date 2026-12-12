import InvarGenT.Multi.Compact
import InvarGenT.Multi.Coupled
import InvarGenT.Lattice.Capture

namespace InvarGenT.Lattice.Multi.Controls
abbrev plain := discrete 0

/-- Each hidden output sees a different input. The first scope also
    lists an irrelevant name and a forbidden sibling. -/
def splitTask (allowFirst : Bool) : Task plain :=
  ⟨[],[⟨.join (.name 0) (.name 1),.join (.name 2) (.name 3)⟩,
       ⟨.name 2,.name 0⟩,⟨.name 3,.name 1⟩],
    [2,3],fun x => if x = 2 then (if allowFirst then [0,3,4] else [3,4]) else [1]⟩

theorem reduced : (splitTask true).visible 2 = [0] ∧ (splitTask true).visible 3 = [1] ∧
    (splitTask true).rows.length = 4 ∧ (splitTask true).cells.length = 4 := by decide

theorem split_result :
    (splitTask true).report .finiteJoins 0 .high = some [(2,"v0"),(3,"v1")] := by decide

theorem split_iff (r : Reading) (allow : Bool) : (splitTask allow).Solvable r ↔ allow := by
  rw [← Task.synthesize_iff _ _ .high]
  cases r <;> cases allow <;> decide

/-- There are two incomparable constant solutions to a partition of top.
    No propagation direction alone is syntactically deterministic. -/
def partition : Task plain :=
  ⟨[],[⟨.top,.join (.name 0) (.name 1)⟩,⟨.meet (.name 0) (.name 1),.bot⟩],
    [0,1],fun _ => []⟩

theorem branches : partition.horn .low = false ∧ partition.horn .high = false ∧
    (partition.plan 0).isNone ∧ ((partition.plan 1).map (fun q => q.2.length)) = some 1 := by
  decide

theorem branch_result :
    (partition.report .pairs 1 .low) = some [(0,"⊥"),(1,"⊤")] := by decide

def side (i : Name) : Terms plain := fun x => if x = i then .top else .bot

theorem sides (r : Reading) : partition.Solution r (side 0) ∧ partition.Solution r (side 1) := by
  constructor <;> constructor
  · simp [partition,Task.Scoped,side,Tree.InScope,Tree.reads]
  · rw [← partition.local_iff r.live_nil]
    simp [Task.Local,partition,Task.write,side,Point.val,Point.satisfies,Satisfies,Edge.holds,
      Point.atBit,Tree.eval,boolDL]
  · simp [partition,Task.Scoped,side,Tree.InScope,Tree.reads]
  · rw [← partition.local_iff r.live_nil]
    simp [Task.Local,partition,Task.write,side,Point.val,Point.satisfies,Satisfies,Edge.holds,
      Point.atBit,Tree.eval,boolDL]

theorem no_least (r : Reading) : ¬∃ t, partition.Solution r t ∧
    ∀ u, partition.Solution r u → partition.Below t u := by
  rintro ⟨t,ok,minimal⟩
  let v : Point plain := ⟨plain.empty,fun _ => false⟩
  have all := (partition.local_iff r.live_nil _).mpr ok.2 v
    (by simp [partition,Point.satisfies,Satisfies])
  have bit : (v.val (t 0) || v.val (t 1)) := all _ (.head _) rfl
  rcases (Bool.or_eq_true ..).mp bit with left | right
  · exact Bool.false_ne_true (minimal _ (sides r).2 0 (.head _) v.atBit v.env left)
  · exact Bool.false_ne_true (minimal _ (sides r).1 1 (.tail _ (.head _)) v.atBit v.env right)

/-- The finite-join and pair readings disagree only on feasibility.
    An impossible goal makes the distinction observable. -/
def vacuity : Task Binary.p :=
  ⟨[Pair.Control.three],[⟨.top,.name 0⟩,⟨.name 0,.name 1⟩,⟨.name 1,.bot⟩],
    [0,1],fun _ => []⟩

theorem readings : vacuity.Solvable .finiteJoins ∧ ¬ vacuity.Solvable .pairs := by
  constructor
  · refine ⟨_,vacuity.default_scoped,vacuity.vacuous ?_ _⟩
    exact fun h => Bool.eq_false_iff.mp Pair.Control.no ((Lattice.sat_iff _).mpr h)
  · rintro ⟨t,_,ok⟩
    obtain ⟨a,h,ρ,pre⟩ := (Pair.satisfiable_iff _).mp Pair.Control.yes
    have goals := ok a h ρ pre
    exact a.d.strict (a.d.trans (goals _ (.head _)) (a.d.trans
      (goals _ (.tail _ (.head _))) (goals _ (.tail _ (.tail _ (.head _))))))

def labels (i : Fin Coupled.schema.k) := ["A","B","C","D","X","U","V"][i.val]!

def coupledResult (d : Direction) :=
  (Coupled.joint.search d).map fun f =>
    (Coupled.joint.bindings (Coupled.joint.compact d f)).map fun (x,u) => (x,Task.render labels u)

end InvarGenT.Lattice.Multi.Controls
