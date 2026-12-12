import JCA.Instance.Reduction

namespace JCA.Binary.Problem
variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

/-- A single row allows arbitrary data. Use empty Z lists. For each
    checked goal supply the required first cell as Y. The other goals
    have identical Y and Z. -/
def localTuple (R : Problem L H) (d : H → Raw) (row : Bool) : R.Tuple Empty where
  coord
    | .inl x => d x
    | .inr (i,true) =>
      if R.group i = row then cell L i (encode L d (R.lhs i)) .a else .a
    | .inr (_,false) => .a
  slot _ := .a

def Plan.fillRow (D : R.Plan) (d : H → Raw) (row : Bool) : R.Tuple Empty :=
  { R.localTuple d row with slot := D.value row (R.localTuple d row) }

theorem Plan.fillRow_ok (D : R.Plan) {d : H → Raw} (data : ∀ x, One (d x)) (row : Bool) :
    (D.fillRow d row).Single ∧ D.premise row (D.fillRow d row) ∧
    conclusion row (D.fillRow d row) := by
  have coord (c) : One ((R.localTuple d row).coord c) := by
    rcases c with x | ⟨i,b⟩
    · exact data x
    · cases b
      · trivial
      · simp only [localTuple]
        split <;> simp [one_encode data]
  refine ⟨⟨coord,?_⟩,fun _ => rfl,fun _ => rfl⟩
  intro s
  change One (D.value row (R.localTuple d row) s)
  unfold value
  split
  · trivial
  · apply Slot.one_other _ data (D.single _)
    rw [payload,one_pack]
    intro t mem
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
    exact coord _

namespace Index

variable (E : R.Index) [DecidableEq I]

/-- Even a negative instance has a joint solution to every premise
    and its own conclusion when the row is taken in isolation. -/
theorem individual (row : Bool) (d : H → Raw) (data : ∀ x, One (d x)) :
    ∃ θ : R.Var → Raw, (∀ x, θ (.inl (.inl x)) = d x) ∧ (∀ v, One (θ v)) ∧
      Satisfies (E.reduce row).premise θ ∧ Satisfies (E.reduce row).conclusion θ := by
  let A := E.plan.fillRow d row
  obtain ⟨one,pre,post⟩ := E.plan.fillRow_ok data row
  refine ⟨A.flat,fun _ => rfl,A.single_iff.mpr one,?_,?_⟩
  · exact (bundle_iff _ _).mpr ((E.premise_iff E.plan row _).mpr pre)
  · exact (bundle_iff _ _).mpr ((E.conclusion_iff E.plan row _).mpr post)

/-- The two consistency witnesses cannot be a single ground assignment
    once there is a goal. Its end slot must change its root. -/
theorem incompatible (i : I) (θ : R.Var → Raw) :
    ¬ ∀ row, Satisfies (E.reduce row).premise θ := by
  intro both
  have pre (row) : E.plan.premise row (tupleOf θ) :=
    (E.premise_iff E.plan row θ).mp ((bundle_iff _ _).mp (both row))
  let s : R.Slot := ⟨i,.last,false⟩
  have first := pre (R.group i) s
  have second := pre (!R.group i) s
  have same : E.plan.value (!R.group i) (tupleOf θ) s =
      E.plan.value (R.group i) (tupleOf θ) s := second.symm.trans first
  simp only [s, Plan.value, Bool.eq_not_self, if_true, if_false] at same
  exact Slot.other_ne _ _ _ _ same

end Index
end JCA.Binary.Problem
