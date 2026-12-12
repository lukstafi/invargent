import JCA.Unary.Selection

namespace JCA.Unary.Links
variable {A X B : Type}

def SimpleSide (w : Expr A X) := w = [] ∨ ∃ x, w = [.inr x]

def Simple (gs : Guarded.GuardList A X B) :=
  ∀ g ∈ gs, SimpleSide g.lhs ∧ SimpleSide g.rhs

/-- Collapse variables that have the same length in a known model.
    Drop occurrences of unknowns assigned the empty word. -/
def collapse (l : X → Nat) : Expr A X → Expr A Nat
  | [] => []
  | .inl a :: t => .inl a :: collapse l t
  | .inr x :: t => if l x = 0 then collapse l t else .inr (l x) :: collapse l t

def trim (k : Nat → Nat) (n : Nat) := if n = 0 then 0 else k n

theorem collapse_length (l : X → Nat) (k : Nat → Nat) (w : Expr A X) :
    length k (collapse l w) = length (fun x => trim k (l x)) w := by
  induction w with
  | nil => rfl
  | cons z t ih =>
    cases z with
    | inl => rw [collapse,length,length,ih]
    | inr x =>
      by_cases h : l x = 0 <;> simp only [collapse,h,if_true,if_false,length,ih,trim,Nat.zero_add]

theorem collapse_size (l : X → Nat) (w : Expr A X) :
    (collapse l w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons z t ih =>
    cases z with
    | inl => exact Nat.succ_le_succ ih
    | inr x => rw [collapse]; split <;> simp only [List.length_cons] <;> omega

def quotient (l : X → Nat) (es : System A X) : System A Nat :=
  es.map fun p => (collapse l p.1,collapse l p.2)

theorem quotient_size (l : X → Nat) (es : System A X) :
    (symbols (quotient l es)).length ≤ Words.Normalize.symbols es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons p es ih =>
    simp only [quotient,symbols,List.map_cons,List.flatMap_cons,List.length_append,
      Words.Normalize.symbols,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Nat.add_le_add (collapse_size l _) (collapse_size l _)) ih

theorem quotient_iff (l : X → Nat) (k : Nat → Nat) (es : System A X) :
    Balanced (quotient l es) k ↔ Balanced es (fun x => trim k (l x)) := by
  simp only [Balanced,quotient,List.forall_mem_map,collapse_length]

/-- Small solutions can retain all identifications of unknowns, including
    assignments to the empty word. The bound counts only plain equations. -/
theorem remap {l : X → Nat} {es : System A X} (h : Balanced es l) :
    ∃ d : Nat → Nat, d 0 = 0 ∧ Balanced es (fun x => d (l x)) ∧
      ∀ n, d n < 2 ^ Words.Normalize.symbols es := by
  have same : (fun x => trim id (l x)) = l := by
    funext x
    by_cases e : l x = 0 <;> simp [trim,e]
  have original := (quotient_iff l id es).mpr (same.symm ▸ h)
  obtain ⟨k,ok,lt⟩ := (Small.bounded_iff _).mp ⟨_,original⟩
  refine ⟨trim k,rfl,(quotient_iff ..).mp ok,fun n => ?_⟩
  unfold trim
  split
  · exact Nat.pow_pos Nat.zero_lt_two
  · exact Nat.lt_of_lt_of_le (lt n)
      (Nat.pow_le_pow_right Nat.zero_lt_two (quotient_size l es))

theorem simple_length {w : Expr A X} (h : SimpleSide w) (l : X → Nat)
    {d : Nat → Nat} (zero : d 0 = 0) :
    length (fun x => d (l x)) w = d (length l w) := by
  rcases h with rfl | ⟨x,rfl⟩
  · exact zero.symm
  · rfl

theorem small {cs : Words.CNF B} {gs : Guarded.GuardList A X B} {es : System A X}
    {σ : X → List A} {v : B → Bool} (simple : Simple gs) (h : Words.Guarded σ v cs gs es) :
    ∃ l, Balanced (Guarded.select v gs es) l ∧ ∀ x, l x < 2 ^ Words.Normalize.symbols es := by
  let l := fun x => (σ x).length
  have ok : Balanced (Guarded.select v gs es) l := balanced ((Guarded.guarded_iff ..).mp h).2
  unfold Balanced at ok
  rw [Guarded.selected] at ok
  obtain ⟨d,zero,plain,lt⟩ := remap (show Balanced es l from ok.2)
  refine ⟨fun x => d (l x),?_,fun x => lt _⟩
  unfold Balanced
  rw [Guarded.selected]
  refine ⟨fun g m active => ?_,plain⟩
  dsimp only
  rw [simple_length (simple g m).1 l zero,simple_length (simple g m).2 l zero]
  exact congrArg d (ok.1 g m active)

theorem short_words [Subsingleton A] {cs : Words.CNF B}
    {gs : Guarded.GuardList A X B} {es : System A X} {σ : X → List A} {v : B → Bool}
    (simple : Simple gs) (h : Words.Guarded σ v cs gs es) :
    ∃ τ, Words.Guarded τ v cs gs es ∧ ∀ x, (τ x).length < 2 ^ Words.Normalize.symbols es := by
  obtain ⟨l,ok,lt⟩ := small simple h
  refine ⟨_,(Guarded.guarded_iff ..).mpr ⟨h.1,instantiate_solves ok⟩,fun x => ?_⟩
  unfold instantiate
  cases first (Guarded.select v gs es)
  · exact Nat.pow_pos Nat.zero_lt_two
  · simpa only [words,List.length_replicate] using lt x

end JCA.Unary.Links
