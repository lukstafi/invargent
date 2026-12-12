import InvarGenT.Multi.Coupled

/- A stronger coupled regression. The extra comparison mentions no
   three-way join of generators. It forces the lower endpoint of the
   original interval. -/
namespace InvarGenT.Lattice.Multi.Coupled
open AlwaysLe

def extra : Edge schema :=
  ⟨.meet (.name 0) (.name 1),.join A (.join (.meet B (.name 1)) C)⟩

def forced : Task schema := {joint with goals := extra :: joint.goals}

private def maxOutside : Point schema :=
  ⟨⟨bits schema.k (fun i => decide (i ≥ 3)),by decide⟩,fun _ => true⟩

/-- Among points missing all three lower generators, the largest
    already contains D. Monotonicity makes D cancellable here. -/
theorem cancel {s : Tree schema} (h : AlwaysLe (.meet s D) lo) : AlwaysLe s lo := by
  apply always_le
  intro v bit
  apply Classical.byContradiction
  intro absent
  have no : ¬ v.val A ∧ ¬ v.val B ∧ ¬ v.val C := by
    change ¬ ((v.val A || v.val B) || v.val C) = true at absent
    simp only [Bool.or_eq_true] at absent
    exact ⟨fun a => absent (.inl (.inl a)),fun b => absent (.inl (.inr b)),fun c => absent (.inr c)⟩
  have above : Point.Above s.reads v maxOutside := by
    refine ⟨fun i m => ?_,fun _ _ _ => rfl⟩
    change (bits schema.k (fun j => decide (j ≥ 3))).getMsbD i
    rw [read_bits i.isLt,decide_eq_true_eq]
    rcases Nat.lt_or_ge i.val 3 with small | large
    · have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases cases with eq | eq | eq <;> rw [eq] at m
      · exact (no.1 m).elim
      · exact (no.2.1 m).elim
      · exact (no.2.2 m).elim
    · exact large
  have up := Point.up above (fun _ h => h) bit
  have hit : maxOutside.val (.meet s D) :=
    Bool.and_eq_true_iff.mpr ⟨up,by decide⟩
  exact (by decide : ¬maxOutside.val lo) (h maxOutside.atBit maxOutside.env hit)

private theorem old_and_extra (r : Reading) (t : Terms schema) :
    forced.Works r t ↔ joint.Works r t ∧
      AlwaysLe (.meet (t 0) (t 1)) (.join A (.join (.meet B (t 1)) C)) := by
  rw [Task.unconditional (D:=forced) rfl,Task.unconditional (D:=joint) rfl,
    show forced.goals = extra :: joint.goals from rfl,List.forall_mem_cons,and_comm]
  have same (s : Tree schema) : forced.subst t s = joint.subst t s := by
    induction s with
    | join | meet => simp_all [Task.subst]
    | _ => rfl
  simp only [same]
  rfl

theorem forced_iff (r : Reading) (t : Terms schema) :
    forced.Works r t ↔ AlwaysLe lo (t 0) ∧ AlwaysLe (t 0) lo ∧
      AlwaysLe D (t 1) ∧ AlwaysLe (t 1) D := by
  rw [old_and_extra,interval]
  constructor
  · rintro ⟨⟨lower,_,d,back⟩,le⟩
    refine ⟨lower,cancel ?_,d,back⟩
    apply always_le
    intro v both
    have hits : v.val (t 0) ∧ v.val D := Bool.and_eq_true_iff.mp both
    have yes : v.val (.meet (t 0) (t 1)) :=
      Bool.and_eq_true_iff.mpr ⟨hits.1,d v.atBit v.env hits.2⟩
    have goal : v.val (.join A (.join (.meet B (t 1)) C)) := le v.atBit v.env yes
    change (v.val A || ((v.val B && v.val (t 1)) || v.val C)) = true at goal
    change ((v.val A || v.val B) || v.val C) = true
    simp only [Bool.or_eq_true,Bool.and_eq_true] at *
    rcases goal with a | ⟨b,_⟩ | c
    · exact .inl (.inl a)
    · exact .inl (.inr b)
    · exact .inr c
  · rintro ⟨lower,upper,d,back⟩
    refine ⟨⟨lower,upper.trans nonempty,d,back⟩,?_⟩
    apply always_le
    intro v both
    have hits : v.val (t 0) ∧ v.val (t 1) := Bool.and_eq_true_iff.mp both
    have goal : v.val lo := upper v.atBit v.env hits.1
    change ((v.val A || v.val B) || v.val C) = true at goal
    change (v.val A || ((v.val B && v.val (t 1)) || v.val C)) = true
    simp only [Bool.or_eq_true,Bool.and_eq_true] at *
    rcases goal with (a | b) | c
    · exact .inl a
    · exact .inr (.inl ⟨b,hits.2⟩)
    · exact .inr (.inr c)

theorem join_works (r : Reading) : forced.Solution r (bind lo) :=
  ⟨(least r).1,(forced_iff ..).mpr ⟨refl _,refl _,refl _,refl _⟩⟩

theorem meet_fails (r : Reading) : ¬ forced.Works r (bind hi) :=
  fun ok => strict ((forced_iff ..).mp ok).2.1

theorem join_required (r : Reading) (budget : Nat) :
    ∃ t, forced.solve r budget = some t ∧ forced.Solution r t ∧
      forced.Below (bind lo) t ∧ forced.Below t (bind lo) := by
  obtain ⟨t,yes⟩ := Option.isSome_iff_exists.mp
    ((forced.solve_iff r budget).mpr ⟨_,join_works r⟩)
  have ok := forced.solve_sound yes
  obtain ⟨lower,upper,d,back⟩ := (forced_iff ..).mp ok.2
  refine ⟨t,yes,ok,?_,?_⟩
  · intro x m
    simp [forced,joint] at m
    rcases m with rfl | rfl
    · exact lower
    · exact d
  · intro x m
    simp [forced,joint] at m
    rcases m with rfl | rfl
    · exact upper
    · exact back

end InvarGenT.Lattice.Multi.Coupled
