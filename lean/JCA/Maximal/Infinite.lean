import JCA.Maximal.Rigidity
import JCA.Maximal.Stream

namespace JCA.Maximal.Example.Ladder
open Pattern

theorem height_pair (x y : Term Name) :
    Decision.height (pair x y) = max (Decision.height x) (Decision.height y) + 1 := by
  rw [pair,Decision.height]
  change (List.ofFn (fun i : Fin 2 => Decision.height (args x y i))).foldr max 0 + 1 = _
  simp only [List.ofFn_succ,List.ofFn_zero,List.foldr_cons,List.foldr_nil,Nat.max_zero]
  rfl

theorem height_X (m : Nat) : Decision.height (X m) = m + 2 := by
  induction m with
  | zero => rw [X,height_pair]; rfl
  | succ m ih =>
    rw [X,height_pair,ih,Decision.height]
    omega

theorem height_T (m : Nat) : Decision.height (T m) = m + 2 := by
  induction m with
  | zero => rw [T,height_pair]; rfl
  | succ m ih =>
    rw [T,height_pair,ih,Decision.height]
    omega

theorem depth (m : Nat) : height (P m) = m + 3 := by
  simp only [height,List.ofFn_succ,List.ofFn_zero,List.foldr_cons,List.foldr_nil,Nat.max_zero]
  change max (Decision.height (X m)) (max (Decision.height (Y m)) 1) = m + 3
  rw [Y,height_pair,height_X,height_T,Decision.height]
  omega

theorem comparable {m k : Nat} (larger : Above (inst (P m)) (inst (P k))) : m = k := by
  have same := larger.eq ((maximal k).2 _ (success m) larger)
  have eq := height_eq alphabet same
  rw [depth,depth] at eq
  omega

theorem infinite {m k : Nat} (ne : m ≠ k) : Incomparable (inst (P m)) (inst (P k)) :=
  ⟨fun h => ne (comparable h),fun h => ne (comparable h).symm⟩

def letters : List Symbol := [.atom false,.atom true,.pair]

theorem full : ∀ s, s ∈ letters := by
  rintro (b|_)
  · cases b <;> decide
  · decide

theorem exact_stage (k m : Nat) :
    (∃ E ∈ stream U rows letters D C a k, projects E = inst (P m)) ↔ k = m + 3 := by
  rw [output_iff U rows letters D C a alphabet all full]
  have h : At (m+3) (inst (P m)) := ⟨Name,P m,rfl,depth m⟩
  exact ⟨fun ok => ok.2.unique alphabet h,fun e => ⟨maximal m,e.symm ▸ h⟩⟩

/-- A finite list of admissible projections misses a whole maximal
    answer, even if its members use unrelated private name types. -/
theorem escapes {I : Type} {d c : I → Constraint rank (Fin 3)}
    (maxima : ∀ m, IsMax U d c (inst (P m))) (rs : List (Public rank 3))
    (ok : ∀ R ∈ rs, Admissible U d c R) :
    ∃ m, ∀ R ∈ rs, ¬ Above R (inst (P m)) := by
  suffices ∃ k, ∀ m ≥ k, ∀ R ∈ rs, ¬ Above R (inst (P m)) by
    obtain ⟨k,h⟩ := this
    exact ⟨k,h k (Nat.le_refl _)⟩
  induction rs with
  | nil => exact ⟨0,by simp⟩
  | cons R rs ih =>
    obtain ⟨k,h⟩ := ih (fun S mem => ok S (.tail _ mem))
    obtain ⟨_,Q,rfl⟩ := (ok R (.head _)).pattern alphabet
    refine ⟨k + height Q,?_⟩
    intro m ge S mem
    rcases List.mem_cons.mp mem with rfl | t
    · intro bigger
      have smaller := (maxima m).2 _ (ok _ (.head _)) bigger
      have size := height_mono alphabet smaller
      rw [depth] at size
      omega
    · exact h m (by omega) S t

theorem no_finite_cover (rs : List (Public rank 3))
    (ok : ∀ R ∈ rs, Admissible U D C R) :
    ∃ m, ∀ R ∈ rs, ¬ Above R (inst (P m)) := escapes maximal rs ok

theorem no_finite_single_cover (rs : List (Public rank 3))
    (ok : ∀ R ∈ rs, Admissible U oneD oneC R) :
    ∃ m, ∀ R ∈ rs, ¬ Above R (inst (P m)) := escapes single rs ok

end JCA.Maximal.Example.Ladder
