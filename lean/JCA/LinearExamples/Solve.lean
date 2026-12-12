import JCA.LinearExamples.Screen

namespace JCA.LinearExamples
open Pattern Certificate
variable {S B : Type} {rank : S → Nat} {n m r : Nat}
    {D C : Constraint rank (Fin n)} {U : Fin n → Prop}
    {es : Samples rank (Fin n) B} {P : Tuple rank n m} {η : Inputs rank m}

variable [DecidableEq S] [DecidableEq B] (letters : List S)
    (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n))
    (es : Samples rank (Fin n) B)

def budget :=
  bound n (Decision.written D C).nodes.length (volume (names n) es) (arityOf rank letters)

def find : Option (Nat × Tuple rank n (width n es)) :=
  if screen D C es then search letters (verify U D C es) 0 (budget letters D C es)
  else none

def solve : Option (Constraint rank (Fin n ⊕ Fin (width n es))) :=
  (find letters U D C es).map (fun h => Decision.Finite.emit U h.2)

theorem solve_sound (all : ∀ s, s ∈ letters) (A : Alphabet rank) {E}
    (h : solve letters U D C es = some E) :
    Valid U E ∧ Ordinary D C (projects E) ∧ Covers es (projects E) := by
  obtain ⟨⟨a,Q⟩,yes,rfl⟩ := Option.map_eq_some'.mp h
  unfold find at yes
  split at yes
  · exact verified U D C es A (search_sound all yes).1
  · contradiction

theorem solve_iff (all : ∀ s, s ∈ letters) (A : Alphabet rank)
    (nd : Independent (names n) es) :
    (solve letters U D C es).isSome = true ↔ Prefix U D C es := by
  constructor
  · intro h
    obtain ⟨E,yes⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,E,solve_sound letters U D C es all A yes⟩
  · intro ans
    obtain ⟨Q,fr,ok,cov,small⟩ :=
      (certificate A (arity_le rank all) U (Decision.written D C) nd).mp ans
    have yes := (verify_iff U D C es A Q).mpr
      ⟨fr,fun _ => (checks_iff A _ _ _).mp ok,cov⟩
    have fit : Fits Q (0 + budget letters D C es) := by rw [Nat.zero_add]; exact small.fits
    obtain ⟨a,T,h,_⟩ := search_complete all yes fit
    rw [solve,find,if_pos (screen_of D C es A ans),h]
    rfl

theorem plain_solve (all : ∀ s, s ∈ letters) (A : Alphabet rank)
    (nd : Independent (names n) es) :
    (solve letters (fun _ => False) D C es).isSome = true ↔ Plain D C es :=
  (solve_iff letters _ D C es all A nd).trans (plain_iff A _ _ _).symm

end JCA.LinearExamples
