import InvarGenT.Multi.Prime
import InvarGenT.Multi.Solve

/- The coupled two-variable problem req2 from src/LatticeLogicTest.ml. -/
namespace InvarGenT.Lattice.Multi.Coupled
open AlwaysLe

def schema : Order where
  k := 7
  le i j := (i == j) || (i < 3 && 5 ≤ j)
  refl := by simp
  trans := by simp; intros; omega

def A : Tree schema := .gen ⟨0,by decide⟩
def B : Tree schema := .gen ⟨1,by decide⟩
def C : Tree schema := .gen ⟨2,by decide⟩
def D : Tree schema := .gen ⟨3,by decide⟩
def X : Tree schema := .gen ⟨4,by decide⟩
def U : Tree schema := .gen ⟨5,by decide⟩
def V : Tree schema := .gen ⟨6,by decide⟩

def joint : Task schema :=
  let rhs := Tree.join (.join (.name 0) (.name 1)) X
  ⟨[], [⟨A,rhs⟩,⟨B,rhs⟩,⟨C,rhs⟩,⟨D,rhs⟩,
    ⟨.meet X (.name 0),U⟩,⟨.meet X (.name 0),V⟩,⟨.name 1,D⟩],
    [0,1],fun _ => []⟩

def lo := Tree.join (.join A B) C
def hi := Tree.meet U V

theorem dual_horn : joint.horn .low = false ∧ joint.horn .high = true := by decide

private theorem comparisons (r : Reading) (t : Terms schema) :
    joint.Works r t ↔
      (AlwaysLe A (t 0) ∨ AlwaysLe A (t 1)) ∧
      (AlwaysLe B (t 0) ∨ AlwaysLe B (t 1)) ∧
      (AlwaysLe C (t 0) ∨ AlwaysLe C (t 1)) ∧
      (AlwaysLe D (t 0) ∨ AlwaysLe D (t 1)) ∧
      AlwaysLe (t 0) U ∧ AlwaysLe (t 0) V ∧ AlwaysLe (t 1) D := by
  rw [Task.unconditional (D:=joint) rfl]
  simp +decide [joint,A,B,C,D,X,U,V,Task.subst,gen_join,meet_gen,gen_iff,schema]

/-- All solutions, including witnesses larger than any fixed pool.
    The first binding ranges over an interval. The second is forced. -/
theorem interval (r : Reading) (t : Terms schema) :
    joint.Works r t ↔ AlwaysLe lo (t 0) ∧ AlwaysLe (t 0) hi ∧
      AlwaysLe D (t 1) ∧ AlwaysLe (t 1) D := by
  rw [comparisons,lo,hi,join_left,join_left,meet_right]
  constructor
  · rintro ⟨a,b,c,d,u,v,e⟩
    refine ⟨⟨⟨a.resolve_right ?_,b.resolve_right ?_⟩,c.resolve_right ?_⟩,⟨u,v⟩,
      d.resolve_left ?_,e⟩
    · exact fun h => Bool.eq_false_iff.mp (by decide) (gen_iff.mp (h.trans e))
    · exact fun h => Bool.eq_false_iff.mp (by decide) (gen_iff.mp (h.trans e))
    · exact fun h => Bool.eq_false_iff.mp (by decide) (gen_iff.mp (h.trans e))
    · exact fun h => Bool.eq_false_iff.mp (by decide) (gen_iff.mp (h.trans u))
  · rintro ⟨⟨⟨a,b⟩,c⟩,⟨u,v⟩,d,e⟩
    exact ⟨.inl a,.inl b,.inl c,.inr d,u,v,e⟩

theorem nonempty : AlwaysLe lo hi := by
  simp +decide [lo,hi,A,B,C,U,V,join_left,meet_right,gen_iff,schema]

def bind (h : Tree schema) : Terms schema := fun x => if x = 0 then h else D

theorem least (r : Reading) : joint.Solution r (bind lo) := by
  refine ⟨?_,(interval ..).mpr ⟨refl _,nonempty,refl _,refl _⟩⟩
  simp [Task.Scoped,joint,bind,Tree.InScope,Tree.reads,lo,A,B,C,D]

theorem greatest (r : Reading) : joint.Solution r (bind hi) := by
  refine ⟨?_,(interval ..).mpr ⟨nonempty,refl _,refl _,refl _⟩⟩
  simp [Task.Scoped,joint,bind,Tree.InScope,Tree.reads,hi,U,V,D]

theorem strict : ¬ AlwaysLe hi lo := by
  intro le
  let w : schema.World := ⟨bits schema.k (fun i => decide (i ≥ 5)),by decide⟩
  let v : Point schema := ⟨w,fun _ => false⟩
  exact (by decide : ¬ v.val lo) (le v.atBit v.env (by decide : v.val hi))

/-- The maximal witness is different from the join expected in the
    regression test. Both satisfy the same seven comparisons. -/
theorem computes_greatest (r : Reading) (budget : Nat) :
    ∃ t, joint.solve r budget = some t ∧ joint.Solution r t ∧
      joint.Below (bind hi) t ∧ joint.Below t (bind hi) := by
  have found := (joint.projected_iff r .high).mpr ⟨_,greatest r⟩
  obtain ⟨t,yes⟩ := Option.isSome_iff_exists.mp found
  have ok := joint.projected_sound yes
  have maximal := joint.projected_greatest dual_horn.2 yes (greatest r)
  refine ⟨t,?_,ok,maximal,?_⟩
  · have fallback : joint.shortcut = none := by
      have a : ¬joint.Pure .low := by decide
      have b : ¬joint.Pure .high := by decide
      have c : ¬joint.independent := by decide
      simp [Task.shortcut,a,b,c]
    rw [Task.solve,fallback]
    simpa only [dual_horn.2,if_true] using yes
  · obtain ⟨_,upper,_,fixed⟩ := (interval ..).mp ok.2
    intro x mem
    simp only [joint,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact upper
    · exact fixed

end InvarGenT.Lattice.Multi.Coupled
