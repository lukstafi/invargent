import JCA.Decision.Active

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}

/-- The image Y at a generic active input must solve D and C. It
    preserves every rigid letter and is produced by the indicated bodies. -/
structure Frame (U : Fin n → Prop) (D C : Constraint rank (Fin n))
    (μ Y B : Bodies rank n) : Prop where
  solves : Unifies (D ++ C) Y
  fixes : ∀ x, Rigid U μ x → Y x = hole x
  scope : Strategy U B
  produces : ∀ i, (B i).sub Y = Y i

variable {U : Fin n → Prop} {D C : Constraint rank (Fin n)} {μ Y B : Bodies rank n}

theorem specialize {σ : Bodies rank n} (h : Unifies D σ) (δ : Bodies rank n) :
    Unifies D (fun i => (σ i).sub δ) := by
  intro e m
  rw [← sub_sub,← sub_sub,h e m]

theorem at_data (mgu : MGU D μ) {g : Inputs rank n} (sat : Holds D g)
    {δ : Bodies rank n} (pinned : ∀ x, Pinned U μ x → δ x = lift (g x))
    {i : Fin n} (initial : Datum U i) : (μ i).sub δ = lift (g i) := by
  rw [congr_sub (τ := fun x => lift (g x)) (μ i)
    (fun x occ => pinned x ⟨i,initial,occ⟩)]
  have h (p : Term rank n) : p.sub (fun x => lift (g x)) = lift (X := Fin n) (p.eval g) := by
    induction p <;> simp_all only [sub,eval,lift]
  rw [h,congrFun (mgu.ground sat) i]

theorem to_frame (A : Alphabet rank) (inside : InputOnly (Source U) D)
    (mgu : MGU D μ) {η : Inputs rank n} (ok : Good U D C B η) :
    ∃ Y, Frame U D C μ Y B := by
  classical
  let g := play B η
  have sat : Holds D g := (holds_map ..).mp ok.active
  let δ : Bodies rank n := fun x => if Rigid U μ x then hole x else lift (g x)
  let T : Bodies rank n := fun i => (μ i).sub δ
  let Z : Bodies rank n := fun i => (B i).sub T
  have inputs (i) (hi : U i) : Z i = T i := by simp [Z,ok.scope.1 i hi,sub]
  have pinned (x) (h : Pinned U μ x) : δ x = lift (g x) :=
    if_neg (show ¬ Rigid U μ x from fun r => r.2.2 h)
  have keep (i) (hi : Source U i) : T i = Z i := by
    rcases hi with input | data
    · exact (inputs _ input).symm
    have ground := plain ok.scope data
    exact (at_data mgu sat pinned data).trans ((ground.lift η).trans (ground.sub T).symm)
  have pre := same_on_source inside (specialize mgu.unifies δ) keep
  have post : Unifies C Z := by
    intro e m
    apply separate A
    intro θ
    simp only [eval_sub,Z]
    apply ((holds_map ..).mp (ok.relevance (fun i => (T i).eval θ) ?_)) e m
    rw [holds_map]
    simpa only [Z,eval_sub] using pre.instances θ
  refine ⟨Z,⟨?_,?_,ok.scope,?_⟩⟩
  · exact fun e m => (List.mem_append.mp m).elim (pre e) (post e)
  · intro x h
    rw [inputs _ h.1]
    simp [T,h.2.1,sub,δ,h]
  · intro i
    by_cases hi : U i
    · rw [ok.scope.1 i hi,sub]
    exact congr_sub _ (fun x occ => inputs _ (ok.scope.2 i hi x occ).1)

theorem Frame.good (base : Tree rank) (inside : InputOnly (Source U) D)
    (mgu : MGU D μ) (f : Frame U D C μ Y B) : ∃ η, Good U D C B η := by
  have pre : Unifies D Y := fun e m => f.solves e (List.mem_append_left _ m)
  have post : Unifies C Y := fun e m => f.solves e (List.mem_append_right _ m)
  have eqn (i) (θ : Inputs rank n) :
      (B i).eval (fun j => (Y j).eval θ) = (Y i).eval θ := by
    rw [← eval_sub,f.produces]
  refine ⟨fun j => (Y j).eval (fun _ => base),f.scope,?_,?_⟩
  · rw [holds_map,funext (fun i => eqn i _)]
    exact pre.instances _
  intro θ h
  rw [holds_map] at h ⊢
  let g := play B θ
  let t := fun j => (Y j).eval θ
  have active : Holds D g := h
  have data (i) (d : Datum U i) : g i = t i :=
    ((plain f.scope d).eval θ t).trans (eqn i θ)
  have free (x) (r : Rigid U μ x) : g x = t x := by
    simp [g,t,play,f.scope.1 x r.1,f.fixes x r,eval]
  have same (i) (hi : U i) : θ i = t i :=
    ((legal U f.scope).1 θ i hi).symm.trans
      (determined base inside mgu active (pre.instances θ) data free (.inl hi))
  have eq : g = t := by
    funext i
    by_cases hi : U i
    · exact ((legal U f.scope).1 θ i hi).trans (same i hi)
    · exact ((legal U f.scope).2 θ t i hi (fun j hj _ => same j hj)).trans (eqn i θ)
  change Holds C g
  rw [eq]
  exact post.instances θ

/-- The one-implication criterion at an input-and-data premise. -/
theorem frame_iff (A : Alphabet rank) (inside : InputOnly (Source U) D) (mgu : MGU D μ) :
    HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) ↔ ∃ Y B, Frame U D C μ Y B := by
  rw [good_iff A]
  constructor
  · rintro ⟨B,_,ok⟩
    obtain ⟨Y,f⟩ := to_frame A inside mgu ok
    exact ⟨Y,B,f⟩
  · rintro ⟨_,B,f⟩
    exact ⟨B,f.good A.base inside mgu⟩

end JCA.Decision.Active
