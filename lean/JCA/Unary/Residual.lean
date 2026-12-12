import JCA.Unary.Rounding

namespace JCA.Unary.Small
variable {A X : Type} {l : X → Nat} {M t u : Nat}

abbrev Pair (A X : Type) := Expr A X × Expr A X

def width (p : Pair A X) := p.1.length + p.2.length

/-- Encode the signed length difference by offsetting its lower end.
    The digit fits in radix one plus the number of written symbols. -/
def digit (l : X → Nat) (p : Pair A X) :=
  length l p.1 + variables p.1 + literals p.2 - length l p.2

theorem digit_bound {p : Pair A X} (pos : 0 < M) (time : t ≤ M)
    (eq : length l p.1 = length l p.2) :
    digit (cut l M t) p ≤ width p := by
  have := deviation pos time eq
  have a := partition p.1
  have b := partition p.2
  unfold digit width
  omega

theorem digit_eq {p : Pair A X} (pos : 0 < M) (early : t ≤ M) (late : u ≤ M)
    (eq : length l p.1 = length l p.2)
    (same : digit (cut l M t) p = digit (cut l M u) p) :
    length (cut l M t) p.1 + length (cut l M u) p.2 =
      length (cut l M t) p.2 + length (cut l M u) p.1 := by
  have a := deviation pos early eq.symm
  have b := deviation pos late eq.symm
  unfold digit at same
  omega

def volume : System A X → Nat
  | [] => 1
  | p :: s => (width p + 1) * volume s

def code (l : X → Nat) : System A X → Nat
  | [] => 0
  | p :: s => digit l p + (width p + 1) * code l s

theorem volume_le (s : System A X) : volume s ≤ 2 ^ (symbols s).length := by
  induction s with
  | nil => exact Nat.le_refl _
  | cons p s ih =>
    have w : (symbols (p::s)).length = width p + (symbols s).length := by
      simp [symbols,width,Nat.add_assoc]
    rw [w,Nat.pow_add,volume]
    exact Nat.mul_le_mul Nat.lt_two_pow_self ih

theorem fits {s : System A X} (pos : 0 < M) (time : t ≤ M) (h : Balanced s l) :
    code (cut l M t) s < volume s := by
  induction s with
  | nil => exact Nat.zero_lt_one
  | cons p s ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    have upper := Nat.mul_le_mul_left (width p + 1) (ih tail)
    rw [Nat.mul_succ] at upper
    have := digit_bound pos time head
    rw [code,volume]
    omega

/-- Equal codes at two times give identical signed residuals in every
    equation. No assumption on the sign of a residual is needed. -/
theorem same {s : System A X} (pos : 0 < M) (early : t ≤ M) (late : u ≤ M)
    (h : Balanced s l) (eq : code (cut l M t) s = code (cut l M u) s) :
    ∀ p ∈ s, length (cut l M t) p.1 + length (cut l M u) p.2 =
      length (cut l M t) p.2 + length (cut l M u) p.1 := by
  induction s with
  | nil => simp
  | cons p s ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [code,code] at eq
    have d := congrArg (· % (width p + 1)) eq
    simp only [Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (digit_bound pos early head)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (digit_bound pos late head))] at d
    rw [d] at eq
    exact List.forall_mem_cons.mpr ⟨digit_eq pos early late head d,
      ih tail (Nat.mul_left_cancel (Nat.succ_pos _) (Nat.add_left_cancel eq))⟩

end JCA.Unary.Small
