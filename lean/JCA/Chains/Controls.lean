import JCA.Chains.Reduction

namespace JCA.Chains
namespace System
variable {I C X : Type} [DecidableEq I] [DecidableEq C]
    (R : System I C X) (first : I)

/-- Fault injection for the warning in Appendix A. Give the first
    goal the hypotheses E ∪ D in place of E. -/
def broaden : Goal → Goal
  | .test => .colour
  | g => g

def faulty : Binary.Problem R.alphabet (I × X) where
  left := (R.target first).left
  right := (R.target first).right
  member g := R.member first (broaden g)
  range _ _ h := ⟨h.1,Nat.lt_succ_of_le h.2.1⟩
  lhs := R.leftGoal
  rhs := R.rightGoal first
  group := Goal.group
  stage := Goal.stage
  chain := by
    intro j i same _ k h
    have eq : broaden j = broaden i := by
      cases j <;> cases i <;> simp_all [Goal.group,broaden]
    rw [← eq]
    exact h
  binary _ := rfl

def faultyIndex : (R.faulty first).Index where
  goals := allGoals
  data := R.data
  checks g k := (R.index first).checks (broaden g) k

theorem transfer (g : Goal) {s t : Closed I C} (h : R.Conv first (broaden g) s t) :
    (R.faulty first).Converts g s t := by
  refine induction_conv (fun a b => (R.faulty first).Converts g a b)
    (fun _ => .refl _) (fun e => .symm e) (fun e f => .trans e f) ?_
    (fun a _ _ _ ih => .node a ih) h
  intro r ok active
  obtain ⟨k,mem,eq⟩ := R.numbered first ok active
  rw [← eq]
  exact .hyp k mem

/-- The faulty target accepts *every* source substitution. -/
theorem faulty_accepts (d : X → Data C) : (R.faulty first).Solves (copies d) := by
  intro g
  apply R.transfer first g
  change R.Conv first (broaden g)
    (Binary.fill (L := R.alphabet) (copies d) (R.leftGoal g))
    (Binary.fill (L := R.alphabet) (copies d) (R.rightGoal first g))
  rw [fill_sub,fill_sub]
  cases g <;> simp only [broaden,leftGoal,rightGoal,sub_pack,List.map_map,Function.comp_def,
    Pattern.sub,sub_atom,all_iff,sub_paint]
  · intro i
    exact .trans (R.collapse first i _) (.symm (R.collapse first i _))
  · exact fun p => R.collapse first p.1 (d p.2)
  · exact fun p => R.synchronize first p.1 (d p.2)

theorem faulty_answer : HasAnswer (R.faultyIndex first).D (R.faultyIndex first).C :=
  ((R.faultyIndex first).reduction (atom first R.base)).mpr
    ⟨_,R.faulty_accepts first (fun _ => .leaf R.base)⟩

end System

namespace Controls

def bits : Binary.Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩

/-- A variable is tested against two distinct constants. The switch
    adds an equation between the constants in the first test alone. -/
def conflict (enabled : Bool) : System Bool Bool Unit where
  goals := bits
  variables := ⟨[()],fun _ => .head _⟩
  constants := bits
  base := false
  rules i := if enabled && !i then [(.leaf false,.leaf true)] else []
  lhs _ := .leaf (.inr ())
  rhs i := .leaf (.inl i)

theorem free {C : Type} {s t : Data C} (h : Equates [] s t) : s = t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | hyp _ mem => cases mem
  | fork _ _ ih jh => rw [ih,jh]

theorem rejected : ¬ HasAnswer ((conflict false).index false).D
    ((conflict false).index false).C := by
  rw [(conflict false).binary false]
  rintro ⟨d,h⟩
  have a : d () = .leaf false := free (h false)
  have b : d () = .leaf true := free (h true)
  exact Bool.false_ne_true (Data.leaf.inj (a.symm.trans b))

theorem accepted : HasAnswer ((conflict true).index false).D
    ((conflict true).index false).C := by
  rw [(conflict true).binary false]
  refine ⟨fun _ => .leaf true,?_⟩
  intro i
  cases i
  · exact .symm (.hyp (.leaf false,.leaf true) (.head _))
  · exact .refl _

theorem false_positive : HasAnswer ((conflict false).faultyIndex false).D
    ((conflict false).faultyIndex false).C := (conflict false).faulty_answer false

end Controls
end JCA.Chains
