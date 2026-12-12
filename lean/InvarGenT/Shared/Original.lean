import InvarGenT.Shared.Staged

namespace InvarGenT.Runtime.Shared.Run

variable (d : Run) {n k r : Int} {Γ : Env} {t : Ty} {c : Bool} {inv : Invariant}

theorem one_key (h : Typed inv c (d.scopedEnv Γ n) prior t) :
    ∃ j, d.domain n j ∧ t = d.result n j := by
  cases h with
  | app func _ =>
    cases func with
    | app f x =>
      cases f with
      | var inst =>
        obtain ⟨m,j,domain,eq⟩ := inst
        cases eq
        cases x with
        | var type =>
          have := Ty.int.inj (show Ty.int m = .int n from type)
          subst m
          exact ⟨j,domain,rfl⟩

theorem guard_required
    (h : Typed inv c ((d.scopedEnv Γ n).extend [(3,.int r)]) d.consume t) :
    ¬ (1 ≤ r ∧ r ≤ n) := by
  intro band
  cases h with
  | app function _ =>
    cases function with
    | abs arms =>
      cases arms 0 with
      | arm _ go =>
        cases go [] (.wild _) (by simp [Facts]) with
        | guards a b l u body =>
          have test : ∀ i, a i ≤ b i := by
            intro i
            have : i.val < 2 := i.isLt
            have cases : i = ⟨0,by decide⟩ ∨ i = ⟨1,by decide⟩ := by simp [Fin.ext_iff]; omega
            rcases cases with eq | eq <;> subst i
            · let j : Fin (arity 0) := ⟨0,by decide⟩
              have x := l j
              generalize ea : a j = m at x
              cases x
              have y := u j
              cases y with
              | var type =>
                have eb := Ty.int.inj (show Ty.int (b j) = .int r from type)
                exact eb.symm ▸ band.1
            · let j : Fin (arity 0) := ⟨1,by decide⟩
              have x := l j
              have y := u j
              cases x with
              | var one =>
                cases y with
                | var two =>
                  have ea := Ty.int.inj (show Ty.int (a j) = .int r from one)
                  have eb := Ty.int.inj (show Ty.int (b j) = .int n from two)
                  exact ea.symm ▸ eb.symm ▸ band.2
          cases body test

theorem ordinary_step (h : Typed inv c (d.scopedEnv Γ n) d.step t) :
    ∃ j, d.domain n j ∧ ∀ r, d.post n j r → ¬ (1 ≤ r ∧ r ≤ n) := by
  cases h with
  | letIn prior arm =>
    obtain ⟨j,admit,rfl⟩ := d.one_key prior
    refine ⟨j,admit,fun r post => ?_⟩
    cases arm with
    | arm _ go =>
      cases go _ ((d.family.binds 3 (n,j) _).mpr ⟨r,(),post,rfl⟩) (by simp [Facts]) with
      | guards _ _ _ _ body => exact d.guard_required (body fun i => Fin.elim0 i)

theorem staged_impossible (width : 6 ≤ n) :
    ¬Typed inv c (staged.scopedEnv Γ n) staged.step t := by
  intro ok
  obtain ⟨j,⟨_,domain⟩,no⟩ := staged.ordinary_step ok
  let z := if j = n then n-1 else n
  apply no z
  · change OpeningClosure.stagedPost n j z
    unfold OpeningClosure.stagedDomain at domain
    unfold OpeningClosure.stagedPost z
    split <;> omega
  · unfold z; split <;> omega

end InvarGenT.Runtime.Shared.Run

namespace InvarGenT.Runtime.Shared.Run

theorem no_ordinary_definition {n k : Int} (Γ : Env) (width : 6 ≤ n)
    {inv : Invariant} (sizeOK : inv (.int n)) (natOK : inv depth) :
    ¬ Typed inv true (Γ.push 0 staged.scheme) staged.rhs (staged.arrow n k) := by
  intro h
  cases h with
  | abs arms =>
    cases arms 0 with
    | arm _ go =>
      cases go _ (.bind 1 _) (fun _ => ⟨sizeOK,by simpa using sizeOK⟩) with
      | guards _ _ _ _ body =>
        cases body (fun j => Fin.elim0 j) with
        | abs innerArms =>
          cases innerArms 1 with
          | arm _ proceed =>
            cases proceed _ (sp_iff.mpr rfl) (fun _ => ⟨natOK,by simpa using natOK⟩) with
            | guards _ _ _ _ step =>
              exact staged_impossible (Γ := Γ) width (step fun j => Fin.elim0 j)

end InvarGenT.Runtime.Shared.Run
