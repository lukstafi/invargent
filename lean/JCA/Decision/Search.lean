import JCA.Decision.Enumerate

namespace JCA.Decision
open Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  (U : Fin n → Prop) [DecidablePred U]
  (letters : List S) (accept : Bodies rank n → Bool)

def Fits (B : Bodies rank n) (k : Nat) := ∀ j, ¬ U j → height (B j) ≤ k

/-- Try all legal bodies of a given height or less. -/
def level (k : Nat) : Option (Bodies rank n) :=
  (strategies U rank letters k).find? accept

/-- Finish smaller searches first, so that the returned height is
    minimal. Inputs alone require no output nodes. -/
def best : Nat → Option (Nat × Bodies rank n)
  | 0 => (level U letters accept 0).map (0,·)
  | k+1 =>
    match best k with
    | some r => some r
    | none => (level U letters accept (k+1)).map (k+1,·)

structure Winner (accept : Bodies rank n → Bool) (k : Nat) (B : Bodies rank n) : Prop where
  scope : Strategy U B
  yes : accept B = true
  fits : Fits U B k
  least : ∀ T, Strategy U T → accept T = true → ∀ m, Fits U T m → k ≤ m

variable {U letters accept} {k d : Nat} {B : Bodies rank n}

theorem level_some (all : ∀ s, s ∈ letters) (h : level U letters accept k = some B) :
    Strategy U B ∧ accept B = true ∧ Fits U B k := by
  obtain ⟨ok,tall⟩ := (mem_strategies U all).mp (List.mem_of_find?_eq_some h)
  exact ⟨ok,List.find?_some h,fun j hj => (height_iff _).mp (tall j hj)⟩

theorem absent (all : ∀ s, s ∈ letters) (no : best U letters accept k = none)
    {T : Bodies rank n} (ok : Strategy U T) (yes : accept T = true) (fits : Fits U T k) :
    False := by
  have fail : level U letters accept k = none := by
    cases k with
    | zero => simpa [best] using no
    | succ k =>
      rw [best] at no
      split at no
      · contradiction
      · simpa using no
  exact List.find?_eq_none.mp fail T ((mem_strategies U all).mpr
    ⟨ok,fun j hj => (height_iff _).mpr (fits j hj)⟩) yes

theorem optimal (all : ∀ s, s ∈ letters) (h : best U letters accept k = some (d,B)) :
    d ≤ k ∧ Winner U accept d B := by
  induction k with
  | zero =>
    rw [best] at h
    obtain ⟨T,ok,eq⟩ := Option.map_eq_some'.mp h
    cases eq
    obtain ⟨s,a,f⟩ := level_some all ok
    exact ⟨Nat.le_refl _,s,a,f,fun _ _ _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    rw [best] at h
    split at h
    · rename_i r e
      cases h
      obtain ⟨le,win⟩ := ih e
      exact ⟨Nat.le_succ_of_le le,win⟩
    · rename_i no
      obtain ⟨T,ok,eq⟩ := Option.map_eq_some'.mp h
      cases eq
      obtain ⟨s,a,f⟩ := level_some all ok
      refine ⟨Nat.le_refl _,s,a,f,?_⟩
      intro R scope accepted m tall
      apply Nat.lt_of_not_ge
      intro le
      exact absent all no scope accepted (fun j hj => Nat.le_trans (tall j hj) le)

theorem search_iff (all : ∀ s, s ∈ letters) :
    (best U letters accept k).isSome = true ↔
      ∃ T, Strategy U T ∧ accept T = true ∧ Fits U T k := by
  constructor
  · intro h
    obtain ⟨⟨d,T⟩,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨le,w⟩ := optimal all e
    exact ⟨T,w.scope,w.yes,fun j hj => Nat.le_trans (w.fits j hj) le⟩
  · rintro ⟨T,s,yes,tall⟩
    cases e : best U letters accept k with
    | some => rfl
    | none => exact (absent all e s yes tall).elim

end JCA.Decision
