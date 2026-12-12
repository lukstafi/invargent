import JCA.Designated.Hidden
import JCA.Designated.Controls

namespace JCA.Designated.Ports.Difference
open Pattern Controls

/-- ∀ k. ∃ z. ∀ r,port. Replace k and port. The single conclusion
    requires k = f(r). -/
abbrev U : Mask 4 := fun i => i ≠ 1
abbrev K : Mask 4 := fun i => i = 0
abbrev T : Mask 4 := fun i => i = 0 ∨ i = 3
abbrev ord := reflexive U
abbrev pub : Comparison 4 := fun _ j => j = 2
abbrev priv : Mask 4 := fun _ => False

def C : System rank 4 := [⟨hole 0,node true (fun _ => hole 2)⟩]

def candidate : System rank 4 :=
  [⟨hole 0,node true (fun _ => hole 3)⟩,⟨hole 3,hole 2⟩]

theorem forwards :
    HasLead U T ord T .weak (fun _ : Unit => []) (fun _ => C) pub priv := by
  refine ⟨Empty,embed candidate,?_⟩
  exact (single_correct U T ord T .weak [] C pub priv base sig candidate).mp (by decide)

theorem port_late : Hidden U K ord 3 := by unfold Hidden Last; decide

theorem forbidden (publicRead : Comparison 4) (privateRead : Mask 4) :
    ¬ HasLead U K ord T .weak (fun _ : Unit => []) (fun _ => C) publicRead privateRead := by
  apply no_weak (U := U) (K := K) (T := T) (r := 2) (k := 0) sig (by unfold Hidden Last; decide) (by decide) rfl (refl U _)
  · intro i hi no
    cases hi.resolve_left no
    exact port_late
  · intro t s h g e
    have a : t 0 = Tree.node true (rank := rank) (fun _ => t 2) := h _ (.head _)
    have b : s 0 = Tree.node true (rank := rank) (fun _ => s 2) := g _ (.head _)
    exact congrFun (eq_of_heq (Tree.node.inj (a.symm.trans (e.trans b))).2) ⟨0,by decide⟩

theorem solved_forbidden (publicRead : Comparison 4) (privateRead : Mask 4) :
    ¬ HasLead U T ord T .strong (fun _ : Unit => []) (fun _ => C) publicRead privateRead := by
  have ports : Final U K T ord := by unfold Final; decide
  have guards : Tests U K T (fun _ : Unit => []) (fun _ => C) := by
    intro k key
    cases (show k = 0 from key)
    exact ⟨(),2,by decide,by simp [InputOnly],true,fun _ => hole 2,.head _,
      ⟨⟨0,by decide⟩,rfl⟩⟩
  rw [← strong_transfer ports]
  rintro ⟨X,E,h⟩
  have both := (solved_tests sig guards).mp h
  exact forbidden _ _ ⟨X,E,both.1.1,both.2⟩

/-- Promotion to the full substituted set changes weak existence.
    Neither strong nor combined escape permits this shortcut. -/
theorem separation :
    HasLead U T ord T .weak (fun _ : Unit => []) (fun _ => C) pub priv ∧
    (¬ HasLead U K ord T .weak (fun _ : Unit => []) (fun _ => C) pub priv) ∧
    ¬ HasLead U T ord T .strong (fun _ : Unit => []) (fun _ => C) pub priv :=
  ⟨forwards,forbidden _ _,solved_forbidden _ _⟩

end JCA.Designated.Ports.Difference
