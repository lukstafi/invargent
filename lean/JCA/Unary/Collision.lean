import JCA.Unary.Residual

namespace JCA.Unary.Small
variable {A X : Type} {l : X → Nat} {M t u : Nat}

def shorten (l : X → Nat) (M t u : Nat) (x : X) :=
  l x - cut l M u x + cut l M t x

theorem conservation (l : X → Nat) (t : Nat) (pos : 0 < M) (time : u ≤ M)
    (w : Expr A X) :
    length (shorten l M t u) w + length (cut l M u) w =
      length l w + length (cut l M t) w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    cases z with
    | inl a => simp only [length]; omega
    | inr x =>
      have cap : cut l M u x ≤ l x := by
        rw [← last (l := l) pos x]
        exact monotone time x
      simp only [length,shorten] at ih ⊢
      omega

theorem unchanged {s : System A X} (h : Balanced s l) (pos : 0 < M)
    (early : t ≤ M) (late : u ≤ M) (eq : code (cut l M t) s = code (cut l M u) s) :
    Balanced s (shorten l M t u) := by
  intro p mem
  have old := h p mem
  have diff := same pos early late h eq p mem
  have left := conservation l t pos late p.1
  have right := conservation l t pos late p.2
  omega

theorem length_mono {a b : X → Nat} (le : ∀ x, a x ≤ b x) (w : Expr A X) :
    length a w ≤ length b w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons z w ih =>
    cases z with
    | inl => exact Nat.add_le_add_left ih _
    | inr x => exact Nat.add_le_add (le x) ih

theorem length_strict {a b : X → Nat} (le : ∀ x, a x ≤ b x) {w : Expr A X}
    {x : X} (mem : .inr x ∈ w) (lt : a x < b x) : length a w < length b w := by
  induction w with
  | nil => contradiction
  | cons z w ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact Nat.add_lt_add_of_lt_of_le lt (length_mono le w)
    · cases z with
      | inl => exact Nat.add_lt_add_left (ih m) _
      | inr y => exact Nat.add_lt_add_of_le_of_lt (le y) (ih m)

/-- Any least-total-length solution gives distinct codes along
    the segment to the origin, sampled once per unit of coordinate x. -/
theorem distinct {s : System A X} (h : Balanced s l)
    (least : ∀ k, Balanced s k → length l (symbols s) ≤ length k (symbols s))
    {x : X} (mem : .inr x ∈ symbols s) (gap : t < u) (late : u ≤ l x) :
    code (cut l (l x) t) s ≠ code (cut l (l x) u) s := by
  intro eq
  have pos : 0 < l x := by omega
  have better := unchanged h pos (Nat.le_trans (Nat.le_of_lt gap) late) late eq
  have smaller : length (cut l (l x) t) (symbols s) < length (cut l (l x) u) (symbols s) :=
    length_strict (monotone (Nat.le_of_lt gap)) mem (by rw [full x pos,full x pos]; exact gap)
  have saved := conservation l t pos late (symbols s)
  have := least _ better
  omega

end JCA.Unary.Small
