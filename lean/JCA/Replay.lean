import JCA.Rows

namespace JCA.Binary.Problem

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  {P : R.Tuple X}

namespace Scoped

variable (S : Scoped P)

/-- Freeze every parameter outside the image of the slots to a. -/
noncomputable def replace {Y : Type} (values : R.Slot → Bin Y) (x : X) : Bin Y := by
  classical
  exact if h : ∃ s, S.param s = x then values h.choose else .a

@[simp] theorem at_param {Y : Type} (values : R.Slot → Bin Y) (s : R.Slot) :
    S.replace values (S.param s) = values s := by
  have h : ∃ u, S.param u = S.param s := ⟨s,rfl⟩
  simp only [replace, dif_pos h, S.unique h.choose_spec]

theorem replace_one {Y : Type} {values : R.Slot → Bin Y} (ok : ∀ s, One (values s)) :
    ∀ x, One (S.replace values x) := by
  intro x
  unfold replace
  split
  · exact ok _
  · trivial

noncomputable def instanceAt (v : R.Slot → Raw) := P.subst (S.replace v)

@[simp] theorem slot_value (v : R.Slot → Raw) (s : R.Slot) :
    (S.instanceAt v).slot s = v s := by
  change (P.slot s).sub (S.replace v) = _
  rw [S.hole, BinaryJCA.Tree.sub, at_param]

theorem coord_eq {v w : R.Slot → Raw} {c : Coord H I}
    (agree : ∀ s, ¬ R.Protects s.owner c → v s = w s) :
    (S.instanceAt v).coord c = (S.instanceAt w).coord c := by
  apply sub_agree
  intro x occ
  unfold replace
  split
  · rename_i h
    apply agree
    intro bad
    exact S.excluded _ c bad (h.choose_spec.symm ▸ occ)
  · rfl

noncomputable def common : H → Raw :=
  (S.instanceAt fun _ => .a).inputs

theorem inputs (v : R.Slot → Raw) : (S.instanceAt v).inputs = S.common := by
  funext h
  exact S.coord_eq (c := .inl h) fun _ bad => (bad trivial).elim

theorem proof_eq {v w : R.Slot → Raw} (i : I) (which : Bool)
    (agree : ∀ s, R.Available i s.owner → v s = w s) :
    (S.instanceAt v).proofAt i which = (S.instanceAt w).proofAt i which := by
  exact S.coord_eq (c := .inr (i,which)) fun s h => agree s (Classical.byContradiction h)

variable (D : R.Plan) (row : Bool)

/-- Changing all slots simultaneously is convenient. The checking group
    stays at a. The first n stages of the other group stabilize in n steps. -/
noncomputable def update (v : R.Slot → Raw) (s : R.Slot) :=
  D.value row (S.instanceAt v) s

noncomputable def run : Nat → R.Slot → Raw
  | 0 => fun _ => .a
  | n+1 => S.update D row (run n)

theorem clean (n : Nat) (s : R.Slot) (checked : R.group s.owner = row) :
    S.run D row n s = .a := by
  cases n with
  | zero => rfl
  | succ => simp [run, update, Plan.value, checked]

theorem lower {v w : R.Slot → Raw} (j : I) (other : R.group j ≠ row)
    (same : ∀ s, R.group s.owner = row ∨ R.stage s.owner < R.stage j → v s = w s) :
    D.payload (S.instanceAt v) j = D.payload (S.instanceAt w) j := by
  unfold Plan.payload
  apply congrArg
  apply List.map_congr_left
  intro c mem
  have protectedCoord := (D.exactList j _).mp mem
  cases c with
  | inl => exact S.coord_eq fun _ bad => (bad trivial).elim
  | inr proofCoord =>
    obtain ⟨i,which⟩ := proofCoord
    apply S.proof_eq i which
    intro s allowed
    apply same
    by_cases eq : R.group i = row
    · exact .inl (allowed.1.trans eq)
    · have group : R.group j = R.group i := by
        cases a : R.group i <;> cases b : R.group j <;> cases row <;> simp_all
      have prior : R.stage i < R.stage j := by
        apply Nat.lt_of_not_ge
        intro le
        exact protectedCoord ⟨group,le⟩
      exact .inr (Nat.lt_of_le_of_lt allowed.2 prior)

theorem update_eq {v w : R.Slot → Raw} (s : R.Slot)
    (same : ∀ t, R.group t.owner = row ∨ R.stage t.owner < R.stage s.owner → v t = w t) :
    S.update D row v s = S.update D row w s := by
  unfold update Plan.value
  split
  · rfl
  · rename_i other
    rw [S.inputs, S.inputs, S.lower D row _ other same]

theorem stable (n : Nat) (s : R.Slot) (early : R.stage s.owner < n)
    (k : Nat) (enough : R.stage s.owner < k) :
    S.run D row n s = S.run D row k s := by
  induction n generalizing s k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [run, run]
      apply S.update_eq
      intro t h
      rcases h with checked | lt
      · rw [S.clean D row n t checked, S.clean D row k t checked]
      · exact ih t (by omega) k (by omega)

noncomputable def final (s : R.Slot) := S.run D row (R.stage s.owner + 1) s

theorem fixed (s : R.Slot) : S.final D row s = S.update D row (S.final D row) s := by
  unfold final
  rw [run]
  apply S.update_eq
  intro t h
  rcases h with checked | lt
  · rw [S.clean D row _ t checked, S.clean D row _ t checked]
  · exact S.stable D row _ t lt _ (by omega)

theorem run_one (one : P.Single) (n : Nat) : ∀ s, One (S.run D row n s) := by
  induction n with
  | zero => exact fun _ => trivial
  | succ n ih =>
    intro s
    have ok (c : Coord H I) : One ((S.instanceAt (S.run D row n)).coord c) :=
      one_sub (one.1 _) (fun x _ => S.replace_one ih x)
    rw [run, update, Plan.value]
    split
    · trivial
    · apply Slot.one_other _ (fun x => ok (.inl x)) (D.single _)
      rw [Plan.payload, one_pack]
      intro t mem
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
      exact ok c

theorem witness (one : P.Single) :
    (∀ x, One (S.replace (S.final D row) x)) ∧ D.premise row (S.instanceAt (S.final D row)) := by
  refine ⟨S.replace_one (fun s => S.run_one D row one _ s), ?_⟩
  intro s
  rw [slot_value]
  exact S.fixed D row s

end Scoped
end JCA.Binary.Problem

namespace JCA.Binary.Problem

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    {D : R.Plan} {P : R.Tuple X}

abbrev Local (R : Problem L H) (i : I) := {s : R.Slot // R.Available i s.owner}

namespace Scoped
variable (S : Scoped P) (i : I)

noncomputable def localize (s : R.Slot) : Bin (R.Local i) := by
  classical
  exact if h : R.Available i s.owner then .hole ⟨s,h⟩ else .a

noncomputable def body (which : Bool) :=
  (P.proofAt i which).sub (S.replace (localize i))

theorem readback (which : Bool) (v : R.Slot → Raw) (localValues : R.Local i → Raw)
    (agree : ∀ s, v s.val = localValues s) :
    (S.body i which).sub localValues = (S.instanceAt v).proofAt i which := by
  unfold body
  rw [sub_comp]
  apply sub_agree
  intro x occ
  unfold replace
  split
  · rename_i h
    have allowed : R.Available i h.choose.owner := by
      apply Classical.byContradiction
      intro absent
      exact S.excluded _ (.inr (i, which)) absent (h.choose_spec.symm ▸ occ)
    simp only [localize, dif_pos allowed, BinaryJCA.Tree.sub]
    exact (agree ⟨h.choose,allowed⟩).symm
  · rfl

theorem conclusion_at (ok : Answer D P) (row : Bool) :
    conclusion row (S.instanceAt (S.final D row)) := by
  have w := S.witness D row ok.single
  exact ok.relevant row _ w.1 w.2

theorem replayed (ok : Answer D P) : R.Replayed S.common i := by
  let row := R.group i
  let checked := S.final D row
  let opposite := S.final D (!row)
  let tag := fun s : R.Local i => D.identifier s.val.edgeId
  let payload := fun s : R.Local i => D.payload (S.instanceAt opposite) s.val.owner
  refine ⟨R.Local i, Subtype.val, tag, payload, S.body i true, S.body i false,
    (fun s => s.property), ?_, ?_⟩
  · have same (s : R.Local i) : checked s.val = .a := S.clean D _ _ _ s.property.1
    rw [S.readback i true checked _ same, S.readback i false checked _ same]
    have h := S.conclusion_at ok row i
    rw [S.inputs, if_pos (show R.group i = row from rfl)] at h
    exact h
  · have same (s : R.Local i) :
        opposite s.val = s.val.other S.common (tag s) (payload s) := by
      have h := S.fixed D (!row) s.val
      unfold update Plan.value at h
      simp only [s.property.1, row, Bool.eq_not_self, if_false, S.inputs] at h
      exact h
    rw [S.readback i true opposite _ same, S.readback i false opposite _ same]
    have h := S.conclusion_at ok (!row) i
    simp only [row, Bool.eq_not_self, if_false] at h
    exact h

end Scoped

/-- Reverse direction of the binary reduction for tuple-pattern answers.
    Both witnesses may differ everywhere. The common substitution is
    constructed from a fresh replay, not taken from either witness. -/
theorem Answer.solution (ok : Answer D P) (base : Ground L) :
    ∃ d, R.Solves d :=
  ⟨_, R.recover base ok.scoped.common (fun i => ok.scoped.replayed i ok)⟩

end JCA.Binary.Problem
