import JCA.Decision.FastCases

namespace JCA.Decision.Active
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  (U : Fin n → Prop) [DecidablePred U] [DecidableEq S]
  (base : Tree rank)
attribute [local instance] termEq

def extract (μ Y : Bodies rank n) : Option (Bodies rank n) :=
  if (names n).all (fun x => decide (Rigid U μ x → Y x = hole x))
  then realize U Y else none

def attempt (μ ν : Bodies rank n) := extract U μ (canonical U μ ν base)

def two (D C : Constraint rank (Fin n)) : Option (Bodies rank n) :=
  (unify D).bind fun μ => (unify (D ++ C)).bind (attempt U base μ)

variable {U base} {D C : Constraint rank (Fin n)} {μ ν Y B : Bodies rank n}

theorem extract_ok (ok : extract U μ Y = some B) (solves : Unifies (D ++ C) Y) :
    Frame U D C μ Y B := by
  unfold extract at ok
  split at ok
  · rename_i test
    obtain ⟨s,p⟩ := realized U ok
    exact ⟨solves,fun x => of_decide_eq_true (List.all_eq_true.mp test x (mem_names x)),s,p⟩
  · contradiction

theorem extract_complete (fix : ∀ x, Rigid U μ x → Y x = hole x)
    (make : ∀ i, ¬ U i → Makes Y (earlier U i) (Y i)) : ∃ B, extract U μ Y = some B := by
  have test : (names n).all (fun x => decide (Rigid U μ x → Y x = hole x)) = true :=
    List.all_eq_true.mpr fun x _ => decide_eq_true (fix x)
  rw [extract,if_pos test]
  exact realize_complete U make

theorem attempt_ok (joint : MGU (D ++ C) ν) (ok : attempt U base μ ν = some B) :
    Frame U D C μ (canonical U μ ν base) B :=
  extract_ok ok (specialize joint.unifies _)

theorem attempt_complete (base : Tree rank) (inside : InputOnly (Source U) D)
    (premise : MGU D μ) (joint : MGU (D ++ C) ν)
    (simple : Simple U μ ν) (f : Frame U D C μ Y B) : ∃ T, attempt U base μ ν = some T :=
  extract_complete (fun _ => canonical_fixes joint f base)
    (canonical_makes base premise joint inside f simple)

theorem two_sound (inside : InputOnly (Source U) D)
    (yes : two U base D C = some B) : ∃ η, Good U D C B η := by
  obtain ⟨μ,first,h⟩ := Option.bind_eq_some.mp yes
  obtain ⟨ν,second,ok⟩ := Option.bind_eq_some.mp h
  exact (attempt_ok (unify_mgu second) ok).good base inside (unify_mgu first)

omit [DecidablePred U] in
theorem necessary_unifications (A : Alphabet rank) (inside : InputOnly (Source U) D)
    (h : HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C)) :
    ∃ μ ν, unify D = some μ ∧ unify (D ++ C) = some ν ∧ ∃ Y B, Frame U D C μ Y B := by
  obtain ⟨B,η,good⟩ := (good_iff A U D C).mp h
  have sat : Holds D (play B η) := (holds_map ..).mp good.active
  have hit : Holds C (play B η) := (holds_map ..).mp (good.relevance η good.active)
  have both : Holds (D ++ C) (play B η) := fun e m => (List.mem_append.mp m).elim (sat e) (hit e)
  obtain ⟨μ,first⟩ := Option.isSome_iff_exists.mp ((unify_iff A.base D).mpr ⟨_,sat⟩)
  obtain ⟨ν,second⟩ := Option.isSome_iff_exists.mp ((unify_iff A.base (D ++ C)).mpr ⟨_,both⟩)
  exact ⟨μ,ν,first,second,(frame_iff A inside (unify_mgu first)).mp h⟩

theorem two_iff (A : Alphabet rank) (base : Tree rank) (inside : InputOnly (Source U) D)
    (simple : ∀ μ ν, unify D = some μ → unify (D ++ C) = some ν → Simple U μ ν) :
    (two U base D C).isSome = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) := by
  rw [Option.isSome_iff_exists,good_iff A]
  constructor
  · rintro ⟨B,ok⟩
    exact ⟨B,two_sound inside ok⟩
  · intro h
    obtain ⟨μ,ν,p,j,_,_,f⟩ := necessary_unifications A inside ((good_iff A _ _ _).mpr h)
    rw [two,p,j]
    exact attempt_complete base inside (unify_mgu p) (unify_mgu j) (simple μ ν p j) f

/-- Decision criterion of FSCD prop:three-block (1). The two calls compute ordinary MGUs of
    D and D together with C. Rigid letters are restored afterwards. -/
theorem blocks_iff (A : Alphabet rank) (base : Tree rank) (inside : InputOnly (Source U) D)
    (blocks : ThreeBlock U) :
    (two U base D C).isSome = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) :=
  two_iff A base inside (fun _ _ _ _ => simple_blocks blocks)

/-- Decision criterion of FSCD prop:three-block (2), for arbitrary prefixes with initial data. -/
theorem monadic_iff (A : Alphabet rank) (base : Tree rank) (inside : InputOnly (Source U) D)
    (mono : ∀ s, rank s ≤ 1) :
    (two U base D C).isSome = true ↔
      HasPrefixAnswer U (fun _ : Unit => D) (fun _ => C) :=
  two_iff A base inside (fun _ _ _ _ => simple_monadic mono)

end JCA.Decision.Active
