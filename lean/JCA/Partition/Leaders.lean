import JCA.Partition.Charge
import JCA.Partition.Instance

namespace JCA.Partition
open Pattern

variable {S : Type} {rank : S → Nat} {R : Instance}

/-- A guided run of the premise unifier that also solves the conclusion. -/
structure Witness (rank : S → Nat) (R : Instance) (E : Constraint rank R.Var) where
  B : R.Var → Pattern rank R.Var
  strategy : Strategy R.U B
  ps : List (Pivot rank R.Var)
  run : Run (E.map (Eqn.map B)) ps
  goal : Unifies ((R.C rank).map (Eqn.map B)) (compose ps)

abbrev Success (rank : S → Nat) (R : Instance) := Witness rank R (R.D rank)

theorem witness_of_answer (A : Alphabet rank) {E : Constraint rank R.Var}
    (answer : HasPrefixAnswer R.U (fun _ : Unit => E) (fun _ => R.C rank)) :
    Nonempty (Witness rank R E) := by
  obtain ⟨B,scope,checked⟩ := (term_strategy _ A _ _).mp answer
  obtain ⟨⟨η,active⟩,valid⟩ := (check_iff A).mpr checked
  obtain ⟨ps,run,_⟩ := guided _ active _ (covered _)
  exact ⟨B,scope,ps,run,(run.mgu.entails A).mp valid⟩

theorem success_of_target (A : Alphabet rank) (answer : R.Target rank) :
    Nonempty (Success rank R) := witness_of_answer A answer

def skip {n : Nat} (c : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  ⟨if i.val < c.val then i.val else i.val+1,by split <;> omega⟩

theorem skip_ne {n : Nat} (c : Fin (n+1)) (i : Fin n) : skip c i ≠ c := by
  intro eq
  have same := congrArg Fin.val eq
  simp only [skip] at same
  split at same <;> omega

theorem skip_inj {n : Nat} (c : Fin (n+1)) {i j : Fin n} (eq : skip c i = skip c j) : i = j := by
  have same := congrArg Fin.val eq
  simp only [skip] at same
  split at same <;> split at same <;> omega

namespace Witness
variable {E : Constraint rank R.Var} (W : Witness rank R E)

noncomputable def μ := compose W.ps

theorem equal_inputs (j : R.Group) (s : Fin (R.capacity+1)) :
    W.μ (R.h j 0) = W.μ (R.h j s) := by
  refine Fin.cases rfl (fun k => ?_) s
  let d : R.Step := ⟨j,k⟩
  have mem : R.conclusion rank d ∈ R.C rank :=
    List.mem_map.mpr ⟨d,mem_slots d,rfl⟩
  have h := W.goal _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
  simp only [Instance.conclusion,Instance.h,Eqn.map,sub,
    W.strategy.1 _ (R.universal _)] at h
  exact h

open Classical in
/-- A group has at most one unchanged coordinate. Choose it if it exists,
    and otherwise reserve index zero provisionally. -/
noncomputable def center (j : R.Group) : Fin (R.capacity + 1) :=
  if h : ∃ s, W.μ (R.h j s) = hole (R.h j s) then h.choose else 0

noncomputable def leader (j : R.Group) := R.h j (W.center j)

theorem center_unique (j : R.Group) (s : Fin (R.capacity+1))
    (fixed : W.μ (R.h j s) = hole (R.h j s)) : s = W.center j := by
  have h : ∃ t, W.μ (R.h j t) = hole (R.h j t) := ⟨s,fixed⟩
  rw [center,dif_pos h]
  have same := (W.equal_inputs j s).symm.trans (W.equal_inputs j h.choose)
  rw [fixed,h.choose_spec] at same
  exact (R.h_inj (Pattern.hole.inj same)).2

noncomputable def other (s : R.Step) := R.h s.row (skip (W.center s.row) s.pos)

theorem other_inj (s t : R.Step) (eq : W.other s = W.other t) : s = t := by
  obtain ⟨j,i⟩ := s
  obtain ⟨k,l⟩ := t
  obtain ⟨same,index⟩ := R.h_inj eq
  change j = k at same
  subst k
  exact congrArg (Slot.mk j) (skip_inj (W.center j) index)

theorem other_ne (s : R.Step) : W.μ (W.other s) ≠ hole (W.other s) :=
  fun h => skip_ne _ _ (W.center_unique _ _ h)

theorem leader_distinct (j : R.Group) (s : R.Step) : W.leader j ≠ W.other s := by
  intro eq
  obtain ⟨same,index⟩ := R.h_inj eq
  subst j
  exact skip_ne _ _ index.symm

theorem others_nd : (R.steps.map W.other).Nodup := nd_map (slots_nd _) W.other_inj

theorem others_changed (x) (mem : x ∈ R.steps.map W.other) :
    compose W.ps x ≠ hole x := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  exact W.other_ne s

include W in
/-- Even an arbitrary replacement for the generated premise, possibly
    containing unary constructors, needs mB equations. -/
theorem cost (A : Alphabet rank) (mono : Monadic rank) :
    R.groups * R.capacity ≤ E.length := by
  have pay := charge mono A.base (P := fun _ => True) (fun _ _ => trivial)
    W.run W.others_nd W.others_changed (fun _ _ => trivial)
  have le := Nat.le_trans pay (count_le _ _)
  rwa [List.length_map,R.counts.2.2.2,List.length_map] at le

end Witness

namespace Success
variable (W : Success rank R)

theorem eqs :
    ((R.D rank).map (Eqn.map W.B)).length = R.groups * R.capacity := by
  rw [List.length_map,(R.size rank).2.1]

/-- The other B inputs in each group already consume the mB equations.
    A change at the provisional leader would require one more equation. -/
theorem fixed (A : Alphabet rank) (mono : Monadic rank) (j : R.Group) :
    W.μ (W.leader j) = hole (W.leader j) := by
  apply Classical.byContradiction
  intro bad
  have nd : (W.leader j :: R.steps.map W.other).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,W.others_nd⟩
    intro mem
    obtain ⟨s,_,eq⟩ := List.mem_map.mp mem
    exact W.leader_distinct j s eq.symm
  have pay := charge mono A.base (P := fun _ => True) (fun _ _ => trivial)
    W.run nd (fun x mem => by
      rcases List.mem_cons.mp mem with rfl | rest
      · exact bad
      · exact W.others_changed _ rest) (fun _ _ => trivial)
  have short := Nat.le_trans pay (count_le _ _)
  rw [W.eqs,List.length_cons,List.length_map,R.counts.2.2.2] at short
  omega

theorem assigned (A : Alphabet rank) (mono : Monadic rank)
    (j : R.Group) (s : Fin (R.capacity + 1)) :
    W.μ (R.h j s) = hole (W.leader j) :=
  (W.equal_inputs j s).symm.trans ((W.equal_inputs j (W.center j)).trans (W.fixed A mono j))

theorem distinct {j k : R.Group} (h : W.leader j = W.leader k) : j = k :=
  (R.h_inj h).1

end Success
end JCA.Partition

namespace JCA.Partition.Success
open Pattern
variable {S : Type} {rank : S → Nat} {R : Instance} (W : Success rank R)

theorem pivot_count (A : Alphabet rank) (mono : Monadic rank) :
    W.ps.length = R.groups * R.capacity := by
  have low : R.groups * R.capacity ≤ W.ps.length := by
    have sub : ∀ x ∈ R.steps.map W.other, x ∈ W.ps.map Pivot.var := by
      intro x mem
      exact Classical.byContradiction fun no => W.others_changed _ mem (unchanged _ no)
    have le := length_le_cover W.others_nd sub
    rwa [List.length_map,List.length_map,R.counts.2.2.2] at le
  have bound := credit mono A.base (P := fun _ => True) (fun _ _ => trivial)
    W.run.unifies W.run
  have le := Nat.le_trans bound (count_le _ _)
  simp only [count_all,List.length_map,(R.size rank).2.1] at le
  exact Nat.le_antisymm le low

/-- Every original premise equation has two different sides after strategy
    substitution, and its fully unified value contains a group leader. -/
theorem tight (A : Alphabet rank) (mono : Monadic rank) :
    ∀ e ∈ (R.D rank).map (Eqn.map W.B),
      e.lhs ≠ e.rhs ∧ ∃ j, occurs (W.leader j) (e.lhs.sub W.μ) := by
  let P : Pattern rank R.Var → Prop := fun p => ∃ j, occurs (W.leader j) p
  have up : Upward P := by
    rintro g args i ⟨j,h⟩
    exact ⟨j,i,h⟩
  have all (x : R.Var) (mem : x ∈ R.steps.map W.other) : P (compose W.ps x) := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    refine ⟨s.row,?_⟩
    change occurs (W.leader s.row) (W.μ (R.h s.row _))
    rw [W.assigned A mono]
    exact rfl
  have le := charge mono A.base up W.run W.others_nd W.others_changed all
  rw [List.length_map,R.counts.2.2.2,← W.eqs] at le
  exact count_full le

end JCA.Partition.Success
