import JCA.Decision.Choices

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  {U : Fin n → Prop} {D C E : Constraint rank (Fin n)} {μ ν κ Y B : Bodies rank n}

theorem Frame.extend (f : Frame U D C μ Y B) (h : Unifies E Y) :
    Frame U D (C ++ E) μ Y B := by
  refine ⟨?_,f.fixes,f.scope,f.produces⟩
  rw [← List.append_assoc]
  exact fun e m => (List.mem_append.mp m).elim (f.solves e) (h e)

theorem Frame.restrict (f : Frame U D (C ++ E) μ Y B) :
    Frame U D C μ Y B := by
  refine ⟨?_,f.fixes,f.scope,f.produces⟩
  have all := f.solves
  rw [← List.append_assoc] at all
  exact fun e m => all e (List.mem_append_left _ m)

variable [DecidablePred U] [DecidableEq S]

theorem resolved (base : Tree rank) (joint : MGU (D ++ C) ν)
    (last : MGU (D ++ (C ++ E)) κ) (f : Frame U D (C ++ E) μ Y B)
    (record : ∀ Z, Shrinks Y Z → Unifies E Z →
      ∀ i, Middle U i → Construct (earlier U i) (ν i) Z) :
    ∃ T, attempt U base μ κ = some T := by
  let K := canonical U μ κ base
  have solves : Unifies (D ++ (C ++ E)) K := specialize last.unifies _
  rw [← List.append_assoc] at solves
  have post : Unifies E K := fun e m => solves e (List.mem_append_right _ m)
  have original : Unifies (D ++ C) K := fun e m => solves e (List.mem_append_left _ m)
  have fixes (x) (r : Rigid U μ x) : K x = hole x := canonical_fixes last f base r
  have pure : Shrinks Y K := fun i g x occ => g x (canonical_subset base last f occ)
  apply extract_complete fixes
  intro i out
  by_cases early : Datum U i
  · exact makes_ground (pure i (f.data early))
  by_cases final : Final U i
  · refine ⟨K i,?_,?_⟩
    · intro y occ
      have hy := (canonical_support base occ).1
      exact (mem_earlier ..).mpr ⟨hy,final y hy⟩
    · exact (congr_sub (τ := hole) _ (fun x occ =>
        fixes x (canonical_support base occ))).trans (sub_id _)
  · have h := record K pure post i ⟨out,early,final⟩
    rwa [Construct,joint.factors original] at h

def trial (U : Fin n → Prop) [DecidablePred U] (base : Tree rank)
    (D C : Constraint rank (Fin n)) (μ : Bodies rank n) (E : Constraint rank (Fin n)) :=
  (unify (D ++ (C ++ E))).bind (attempt U base μ)

variable (base : Tree rank)

theorem trial_sound (inside : InputOnly (Source U) D) (premise : MGU D μ)
    (yes : trial U base D C μ E = some B) : ∃ η, Good U D C B η := by
  obtain ⟨_,eq,ok⟩ := Option.bind_eq_some.mp yes
  exact (attempt_ok (unify_mgu eq) ok).restrict.good base inside premise

theorem trial_complete (inside : InputOnly (Source U) D) (premise : MGU D μ)
    (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B) :
    ∃ E ∈ candidates U μ ν, ∃ T, trial U base D C μ E = some T := by
  obtain ⟨Z,T,small,keep⟩ := prune base joint f
  obtain ⟨E,m,valid,record⟩ := candidates_record base inside premise joint small keep
  have ext := small.extend valid
  have sat := ext.solves.instances (fun _ => base)
  obtain ⟨κ,h⟩ := Option.isSome_iff_exists.mp ((unify_iff base _).mpr ⟨_,sat⟩)
  obtain ⟨R,ok⟩ := resolved base joint (unify_mgu h) ext record
  exact ⟨E,m,R,by rw [trial,h]; exact ok⟩

def guess (U : Fin n → Prop) [DecidablePred U] (base : Tree rank)
    (D C : Constraint rank (Fin n)) (μ ν : Bodies rank n) :=
  (candidates U μ ν).findSome? (trial U base D C μ)

theorem guess_sound (inside : InputOnly (Source U) D) (premise : MGU D μ)
    (yes : guess U base D C μ ν = some B) : ∃ η, Good U D C B η := by
  obtain ⟨_,_,ok⟩ := List.exists_of_findSome?_eq_some yes
  exact trial_sound base inside premise ok

theorem guess_complete (inside : InputOnly (Source U) D) (premise : MGU D μ)
    (joint : MGU (D ++ C) ν) (f : Frame U D C μ Y B) :
    ∃ T, guess U base D C μ ν = some T := by
  cases e : guess U base D C μ ν with
  | some => exact ⟨_,rfl⟩
  | none =>
    obtain ⟨E,m,T,ok⟩ := trial_complete base inside premise joint f
    rw [List.findSome?_eq_none_iff.mp e E m] at ok
    contradiction

end JCA.Decision.Active
