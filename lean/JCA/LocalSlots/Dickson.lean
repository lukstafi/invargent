namespace JCA.LocalSlots
universe u

/-- Increase a multiplicity without introducing a new profile. -/
def More (a b : Nat) := a ≤ b ∧ (a = 0 → b = 0)

namespace Dickson

private theorem least (f : Nat → Nat) (m : Nat) :
    ∃ i, m ≤ i ∧ ∀ j, m ≤ j → f i ≤ f j := by
  have aux (a : Nat) : ∀ i, m ≤ i → f i = a →
      ∃ k, m ≤ k ∧ ∀ j, m ≤ j → f k ≤ f j := by
    induction a using Nat.strongRecOn with
    | ind a ih =>
      intro i hi he
      by_cases h : ∀ j, m ≤ j → f i ≤ f j
      · exact ⟨i,hi,h⟩
      obtain ⟨j,hj⟩ := Classical.not_forall.mp h
      have lower : m ≤ j := Classical.byContradiction fun e => hj (fun h => (e h).elim)
      have lt : f j < a := he ▸ Nat.lt_of_not_le (fun e => hj (fun _ => e))
      exact ih _ lt _ lower rfl
  exact aux _ _ (Nat.le_refl m) rfl

def Increasing (g : Nat → Nat) := ∀ i j, i < j → g i < g j

private def iterate (f : Nat → Nat) (m : Nat) : Nat → Nat
  | 0 => f m
  | i+1 => f (iterate f m i + 1)

private theorem monotone {f : Nat → Nat} (m : Nat) (h : ∀ i, i ≤ f i) :
    Increasing (iterate f m) := by
  intro i j lt
  induction j with
  | zero => omega
  | succ j ih =>
    rw [iterate]
    apply Nat.lt_of_lt_of_le _ (h _)
    by_cases eq : i = j
    · rw [eq]; exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (ih (by omega))

private theorem one (f : Nat → Nat) :
    ∃ g, Increasing g ∧ ∀ i j, i < j → More (f (g i)) (f (g j)) := by
  let next := fun m => (least f m).choose
  have grow (m) : m ≤ next m := (least f m).choose_spec.1
  have below (m j : Nat) (h : m ≤ j) : f (next m) ≤ f j := (least f m).choose_spec.2 j h
  have cut : ∃ m, ∀ a b, m ≤ a → m ≤ b → f (next a) = 0 → f (next b) = 0 := by
    by_cases h : ∀ a, ∃ i, a ≤ i ∧ f i = 0
    · refine ⟨0,fun _ b _ _ _ => ?_⟩
      obtain ⟨i,hb,eq⟩ := h b
      exact Nat.eq_zero_of_le_zero (eq ▸ below b i hb)
    · obtain ⟨m,hm⟩ := Classical.not_forall.mp h
      exact ⟨m,fun a _ ma _ h => (hm ⟨next a,Nat.le_trans ma (grow _),h⟩).elim⟩
  obtain ⟨m,cut⟩ := cut
  let g := iterate next m
  have inc : Increasing g := monotone m grow
  have pos (i) : ∃ a, m ≤ a ∧ g i = next a := by
    induction i with
    | zero => exact ⟨_,Nat.le_refl _,rfl⟩
    | succ i ih =>
      obtain ⟨a,h,e⟩ := ih
      have ge : m ≤ g i := e.symm ▸ Nat.le_trans h (grow a)
      exact ⟨g i + 1,Nat.le_succ_of_le ge,rfl⟩
  refine ⟨g,inc,fun i j lt => ?_⟩
  obtain ⟨a,ma,fa⟩ := pos i
  obtain ⟨b,mb,fb⟩ := pos j
  have up := inc i j lt
  rw [fa,fb] at up ⊢
  exact ⟨below a _ (Nat.le_trans (grow a) (Nat.le_of_lt up)),cut _ _ ma mb⟩

/-- Dickson's lemma with the support fixed. A finite list of coordinates
    suffices, even if their ambient type is infinite. -/
theorem sequence {I : Type} (is : List I) (f : Nat → I → Nat) :
    ∃ g, Increasing g ∧ ∀ a b, a < b → ∀ i ∈ is, More (f (g a) i) (f (g b) i) := by
  induction is with
  | nil => exact ⟨id,fun _ _ h => h,fun _ _ _ _ h => by cases h⟩
  | cons i is ih =>
    obtain ⟨g,inc,h⟩ := ih
    obtain ⟨k,up,more⟩ := one (fun a => f (g a) i)
    refine ⟨g ∘ k,fun _ _ lt => inc _ _ (up _ _ lt),?_⟩
    intro a b lt j mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact more a b lt
    · exact h _ _ (up _ _ lt) j m

variable {A : Type u}

private def prefixList (miss : List A → A) : Nat → List A
  | 0 => []
  | i+1 => miss (prefixList miss i) :: prefixList miss i

private theorem past (miss : List A → A) (i j : Nat) (lt : i < j) :
    miss (prefixList miss i) ∈ prefixList miss j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [prefixList]
    by_cases eq : i = j
    · rw [eq]; exact .head _
    exact .tail _ (ih (by omega))

/-- Any subset has a finite list of representatives covering it from
    below. The subset itself can be the type A. -/
theorem basis (R : A → A → Prop)
    (good : ∀ f : Nat → A, ∃ i j, i < j ∧ R (f i) (f j)) :
    ∃ xs : List A, ∀ a, ∃ b ∈ xs, R b a := by
  classical
  apply Classical.byContradiction
  intro h
  have bad (xs : List A) : ∃ a, ¬ ∃ b ∈ xs, R b a :=
    Classical.not_forall.mp (fun yes => h ⟨xs,yes⟩)
  let miss xs := (bad xs).choose
  obtain ⟨i,j,lt,p⟩ := good (fun n => miss (prefixList miss n))
  exact (bad (prefixList miss j)).choose_spec ⟨_,past miss i j lt,p⟩

end Dickson
end JCA.LocalSlots
