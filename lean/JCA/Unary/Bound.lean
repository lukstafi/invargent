import JCA.Unary.Collision

namespace JCA.Unary.Small
variable {A X : Type}

/-- Delete the last input and move the last output into the freed slot. -/
private theorem count {n k : Nat} (f : Nat → Nat)
    (bound : ∀ i, i < n → f i < k)
    (unique : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ k := by
  induction k generalizing n f with
  | zero =>
    by_cases h : n = 0
    · omega
    have := bound 0 (by omega)
    omega
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      let g (i : Nat) := if f i = k then f n else f i
      apply Nat.succ_le_succ
      apply ih g
      · intro i hi
        have h := unique i n hi (Nat.lt_succ_self _)
        have b := bound i (by omega)
        have a := bound n (Nat.lt_succ_self _)
        unfold g; split <;> omega
      · intro i j lt hi
        have ij := unique i j lt (by omega)
        have ni := unique i n (by omega) (Nat.lt_succ_self _)
        have nj := unique j n hi (Nat.lt_succ_self _)
        unfold g; split <;> split <;> omega

theorem volume_pos (s : System A X) : 0 < volume s := by
  induction s with
  | nil => exact Nat.zero_lt_one
  | cons p s ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem least_bound {s : System A X} {l : X → Nat} (h : Balanced s l)
    (least : ∀ k, Balanced s k → length l (symbols s) ≤ length k (symbols s))
    {x : X} (mem : .inr x ∈ symbols s) : l x < volume s := by
  by_cases pos : 0 < l x
  · refine count (n := l x + 1) (fun i => code (cut l (l x) i) s)
      (fun i hi => fits pos (Nat.le_of_lt_succ hi) h) ?_
    exact fun i j lt hi => distinct h least mem lt (Nat.le_of_lt_succ hi)
  · rw [show l x = 0 by omega]
    exact volume_pos _

theorem minimum {s : System A X} (l : X → Nat) (h : Balanced s l) :
    ∃ b, Balanced s b ∧ ∀ k, Balanced s k → length b (symbols s) ≤ length k (symbols s) := by
  classical
  generalize he : length l (symbols s) = n
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases low : ∀ k, Balanced s k → n ≤ length k (symbols s)
    · exact ⟨l,h,he.symm ▸ low⟩
    obtain ⟨k,hk⟩ := Classical.not_forall.mp low
    obtain ⟨yes,small⟩ := Classical.not_imp.mp hk
    exact ih _ (Nat.lt_of_not_le small) k yes rfl

theorem agree {w : Expr A X} {l b : X → Nat}
    (h : ∀ x, Sum.inr x ∈ w → l x = b x) : length l w = length b w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    have eq := ih (fun x m => h x (.tail _ m))
    cases z with
    | inl => rw [length,length,eq]
    | inr x => rw [length,length,eq,h x (.head _)]

/-- Every length is below the product, over the equations, of one
    plus the number of symbols in that equation. -/
theorem volume_bound {s : System A X} {l : X → Nat} (h : Balanced s l) :
    ∃ b, Balanced s b ∧ ∀ x, b x < volume s := by
  obtain ⟨k,good,least⟩ := minimum l h
  let b := fun x => min (k x) (volume s - 1)
  have same (x : X) (m : Sum.inr x ∈ symbols s) : b x = k x :=
    Nat.min_eq_left (by have := least_bound good least m; omega)
  refine ⟨b,?_,fun x => by have := volume_pos s; unfold b; omega⟩
  intro p hp
  rw [agree (w := p.1) (b := k) (fun x m =>
        same x (List.mem_flatMap.mpr ⟨p,hp,List.mem_append_left _ m⟩)),
      agree (w := p.2) (b := k) (fun x m =>
        same x (List.mem_flatMap.mpr ⟨p,hp,List.mem_append_right _ m⟩))]
  exact good _ hp

theorem bounded_iff (s : System A X) :
    (∃ l, Balanced s l) ↔ ∃ l, Balanced s l ∧ ∀ x, l x < 2 ^ (symbols s).length := by
  constructor
  · rintro ⟨l,h⟩
    obtain ⟨b,yes,lt⟩ := volume_bound h
    exact ⟨b,yes,fun x => Nat.lt_of_lt_of_le (lt x) (volume_le s)⟩
  · rintro ⟨l,h,_⟩
    exact ⟨l,h⟩

theorem short_words [Subsingleton A] (s : System A X) :
    Sat s ↔ ∃ σ, Solves s σ ∧ ∀ x, (σ x).length < volume s := by
  constructor
  · intro yes
    cases h : first s with
    | none => exact ⟨_,no_literals h,fun _ => volume_pos _⟩
    | some a =>
      obtain ⟨l,ok⟩ := (sat_lengths_iff a s).mp yes
      obtain ⟨b,good,lt⟩ := volume_bound ok
      exact ⟨words a b,(words_iff a s b).mpr good,by simpa [words] using lt⟩
  · rintro ⟨σ,h,_⟩
    exact ⟨σ,h⟩

end JCA.Unary.Small
