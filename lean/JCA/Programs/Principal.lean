import JCA.Programs.Rigidity

namespace JCA.Programs.Replays.Slot
open Pattern

abbrev S := P false

def inferred : Var → S.Term Bool
  | .q => hole false
  | .y | .u => app S false (lift (A false)) (hole true)
  | .z => hole true

theorem instances (g : S.Indices) :
    inst inferred g ↔ g .y = F false (g .z) ∧ g .y = g .u := by
  constructor
  · rintro ⟨θ,e⟩
    rw [funext e]
    simp [inferred,eval,F,S]
  · rintro ⟨hy,hu⟩
    refine ⟨fun i => if i then g .z else g .q,?_⟩
    intro v
    cases v <;> simp [inferred,eval,← hu,hy,F,S]

theorem inferred_ok : Answer false inferred := by
  intro i
  constructor
  · let t := A false
    let q := if i then M false (F false t) t else t
    let θ := fun j : Bool => if j then t else q
    refine ⟨_,⟨θ,fun _ => rfl⟩,?_⟩
    cases i <;> simp [inferred,eval,θ,t,q,M,F,S]
  · intro g h _
    obtain ⟨hy,hu⟩ := (instances g).mp h
    cases i
    · exact (c₁ _ _).mpr hy
    · exact (c₂ _ _).mpr hu

theorem accepted (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType S alphabet Γ inv (S.tag inferred) S.result :=
  (Core.fixed_result _ (compiled false) _ _ _).mpr inferred_ok

variable {H : Type} {Q : Var → S.Term H}

/-- At a witness of the second arm, u = y is strictly smaller than q.
    Thus u, like y and z, is independent of the slot. -/
theorem principal (ok : Answer false Q) (g : S.Indices) (h : inst Q g) : inst inferred g := by
  classical
  obtain ⟨x,eq,freeY,freeZ⟩ := slot_param ok
  have freeU : ¬ occurs x (Q .u) := by
    obtain ⟨w,⟨θ,e⟩,pre⟩ := (ok true).1
    have hu : w .y = w .u := (c₂ _ _).mp ((ok true).2 _ ⟨θ,e⟩ pre)
    have q := (e .q).symm.trans ((d₂ _ _).mp pre)
    rw [eq,eval] at q
    intro occ
    have le := occurs_size occ θ
    rw [q,← e,← hu] at le
    exact Nat.not_le_of_lt (left_lt _ true _ _) le
  refine (instances _).mpr ⟨rigid ok g h,?_⟩
  obtain ⟨θ,e⟩ := h
  let ρ := fun u => if u = x then M false (g .y) (g .z) else θ u
  have same (v : Var) (no : ¬ occurs x (Q v)) : (Q v).eval ρ = g v :=
    (congr_eval _ fun u occ => if_neg (show u ≠ x from fun same => no (same ▸ occ))).trans
      (e _).symm
  have pre : Holds (S.embed D true) (fun v => (Q v).eval ρ) := by
    rw [d₂,same .y freeY,same .z freeZ,eq,eval]
    simp [ρ]
  have hy : (Q .y).eval ρ = (Q .u).eval ρ :=
    (c₂ _ _).mp ((ok true).2 _ ⟨ρ,fun _ => rfl⟩ pre)
  exact (same .y freeY).symm.trans (hy.trans (same .u freeU))

/-- The result cannot depend on a parameter. Assign A to *every*
    parameter. This opens the first clause but A and R differ. -/
theorem only_R (ok : Answer false Q) (t : S.Term H)
    (ret : ∀ θ i, Holds (S.embed D i) (fun v => (Q v).eval θ) → t.eval θ = S.R) :
    t = S.result := by
  obtain ⟨x,eq,_⟩ := slot_param ok
  have e := ret (fun _ => A false) false ((d₁ _ _).mpr (by rw [eq]; rfl))
  cases t with
  | hole y => cases (Tree.node.inj e).1
  | node s args =>
    have head := (Tree.node.inj e).1
    subst s
    rw [Program.result]
    congr 1; funext j; exact nomatch j

/-- The printed slot type is principal among *whole* live schemes. -/
theorem principal_scheme {Γ : InvarGenT.Env} {inv : InvarGenT.Invariant} {p : S.Term H}
    (typed : Core.Sound S alphabet Γ inv p) (live : Core.Live S alphabet p)
    (θ : H → S.Ty) :
    ∃ ρ, p.eval θ = (Core.function S (S.tag inferred) S.result).eval ρ := by
  obtain ⟨s,t,rfl⟩ := Core.decompose _ _ typed
  have both := (Core.live_iff _ _ _ _ _ _).mp ⟨typed,live⟩
  obtain ⟨Q,rfl⟩ := Core.domain _ _ both
  obtain ⟨ok,ret⟩ := (Core.exact_type alphabet (compiled false) _ _ _ _).mp both
  obtain ⟨ρ,e⟩ := principal ok _ ⟨θ,fun _ => rfl⟩
  exact ⟨ρ,by rw [Core.eval_function,Core.eval_function,Program.tag_eval,Program.tag_eval,
    funext e,only_R ok t ret]; simp⟩

/-- The same inclusion for every projected answer to the raw equations. -/
theorem principal_solution {B : Type} {F : Constraint S.rank (S.Id ⊕ B)}
    (ok : S.Solution F) (s t : S.Ty) (pair : S.Pair F s t) :
    S.Pair ((compiled false).install inferred S.result) s t := by
  obtain ⟨Q,pres,_⟩ := Program.realize ok
  have valid := (compiled false).answer ok pres
  have result : Q (S.pos .ret) = S.result := by
    apply only_R valid
    intro θ i pre
    have m := (Program.range_pair ok pres _ _).mpr ⟨θ,rfl,rfl⟩
    exact ((compiled false).on_case ok m i pre).2
  obtain ⟨θ,rfl,rfl⟩ := (Program.range_pair ok pres s t).mp pair
  rw [(compiled false).fixed_pair]
  exact ⟨⟨_,principal valid _ ⟨θ,fun _ => rfl⟩,rfl⟩,by rw [result]; simp⟩

end JCA.Programs.Replays.Slot
