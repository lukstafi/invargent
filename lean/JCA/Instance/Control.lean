import JCA.Instance.Reduction

/- One variable x, two constants a and b, and a goal in each group.
   Both x = a and x = b have separate solutions. Adding a = b to the
   first goal alone gives a common solution, x := b. -/
namespace JCA.Binary.Control

def bits : Cover Bool := ⟨[false,true], by intro b; cases b <;> simp⟩
def alphabet := layout bits bits (fun _ => 0) 1

def atom {X : Type} (b : Bool) : Source alphabet X :=
  .node b fun j => Fin.elim0 j

def test (enabled : Bool) : Problem alphabet Unit where
  left _ := atom false
  right _ := atom true
  member i k := k = 1 ∧ i = false ∧ enabled = true
  range := by
    rintro _ _ ⟨rfl,_,_⟩
    exact ⟨by decide,by decide⟩
  lhs _ := .hole ()
  rhs i := atom i
  group i := i
  stage _ := 0
  chain := by
    intro j i eq
    subst i
    exact fun _ _ h => h
  binary _ := rfl

def table (enabled : Bool) : (test enabled).Index where
  goals := bits
  data := ⟨[()],fun _ => .head _⟩
  checks i k := inferInstanceAs (Decidable (k = 1 ∧ i = false ∧ enabled = true))

/-- Each goal has two end slots. Activating the hypothesis adds two
    half-steps, each with its own pair of slots. -/
theorem counts :
    (table false).slots.items.length = 4 ∧ (table true).slots.items.length = 8 ∧
    (table false).variables.items.length = 9 ∧ (table true).variables.items.length = 13 :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem eval_rhs (env : Unit → Ground alphabet) (enabled i : Bool) :
    fill env ((test enabled).rhs i) = atom i := by
  change fill env (atom i) = atom i
  rw [atom, fill, atom]
  exact congrArg (Pattern.node i) (funext fun j => Fin.elim0 j)

theorem separate (i : Bool) :
    ∃ env, (test false).Converts i (fill env ((test false).lhs i))
      (fill env ((test false).rhs i)) := by
  refine ⟨fun _ => atom i, ?_⟩
  rw [eval_rhs]
  exact .refl _

private theorem rigid {i : Bool} {s t : Ground alphabet} (h : (test false).Converts i s t) :
    s = t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | hyp _ mem => exact Bool.false_ne_true mem.2.2 |>.elim
  | node g _ ih => exact congrArg (Pattern.node g) (funext ih)

theorem no_common_answer :
    ¬ ∃ (X : Type) (p : (test false).Var → Bin X), PatternAnswer (table false).reduce p := by
  rw [(table false).reduce_iff (atom false)]
  rintro ⟨env,h⟩
  have a : env () = atom false := (rigid (h false)).trans (eval_rhs _ _ _)
  have b : env () = atom true := (rigid (h true)).trans (eval_rhs _ _ _)
  exact Bool.false_ne_true (Pattern.node.inj (a.symm.trans b)).1

theorem with_hypothesis :
    ∃ (X : Type) (p : (test true).Var → Bin X), PatternAnswer (table true).reduce p := by
  rw [(table true).reduce_iff (atom false)]
  refine ⟨fun _ => atom true, ?_⟩
  intro i
  rw [eval_rhs]
  cases i
  · have h : (test true).member false 1 := ⟨rfl,rfl,rfl⟩
    exact .symm (.hyp 1 h)
  · exact .refl _

end JCA.Binary.Control
