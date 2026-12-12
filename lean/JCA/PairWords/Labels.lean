import JCA.Groups

namespace JCA.PairWords
open Words Groups
variable {S : Type} {rank : S → Nat} {n : Nat} (s : Signature rank) (b : Letter rank)

abbrev Word (rank : S → Nat) := List (Letter rank)

/-- Different group endings cannot be made equal by adding prefixes. -/
def low (i : Fin n) := applyWord (label s b i 0) s.base

theorem low_shape (i : Fin n) : ∃ v, low s b i = next b v := ⟨_,rfl⟩

theorem low_unique (ne : s.g ≠ b) {i j : Fin n} {u v : Word rank}
    (eq : applyWord u (low s b i) = applyWord v (low s b j)) : i = j := by
  have e : applyWord u (applyWord (label s b i 0) s.base) =
      applyWord v (applyWord (label s b j 0) s.base) := eq
  rw [← apply_append,← apply_append] at e
  have ending := congrArg List.reverse (right_cancel s.base e)
  simp only [label,List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc,List.replicate_zero,
    List.cons.injEq,true_and] at ending
  exact Fin.ext (split_run ne _ _ ending)

end JCA.PairWords


namespace JCA.PairWords
open Words Groups
variable {S : Type} {rank : S → Nat} {n : Nat} (s : Signature rank) (b : Letter rank)

def tailWord (i j : Nat) : Word rank :=
  b :: (List.replicate j s.g ++ b :: (List.replicate i s.g ++ [b,s.g]))

def fixed (i : Fin n) (j : Nat) :=
  next s.g (applyWord (tailWord s b (i.val+1) j) s.base)

def special (k : Nat) :=
  next s.g (next s.g (applyWord (tailWord s b 0 k) s.base))

theorem fixed_shape (i : Fin n) (j : Nat) : ∃ v, fixed s b i j = next s.g (next b v) := ⟨_,rfl⟩
theorem special_shape (k) : ∃ v, special s b k = next s.g (next s.g v) := ⟨_,rfl⟩

variable (ne : s.g ≠ b)
include ne

theorem low_other {i : Fin n} {j k : Nat} {u v : Word rank}
    (eq : applyWord u (low s b i) = applyWord v (applyWord (tailWord s b j k) s.base)) :
    False := by
  rw [low,← apply_append,← apply_append] at eq
  have e := congrArg List.reverse (right_cancel s.base eq)
  simp [tailWord,label,Ne.symm ne] at e

theorem tail_unique {i j k l : Nat} {u v : Word rank}
    (eq : applyWord u (applyWord (tailWord s b i j) s.base) =
      applyWord v (applyWord (tailWord s b k l) s.base)) :
    i = k ∧ j = l := by
  rw [← apply_append,← apply_append] at eq
  have e := congrArg List.reverse (right_cancel s.base eq)
  simp only [tailWord,List.reverse_append,List.reverse_cons,List.reverse_replicate,
    List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc,List.cons.injEq,
    true_and] at e
  obtain rfl := split_run ne _ _ e
  have sub := List.cons.inj (List.append_cancel_left e)
  exact ⟨rfl,split_run ne _ _ sub.2⟩

end JCA.PairWords


namespace JCA.PairWords
open Words
variable {S : Type} {rank : S → Nat} {n : Nat} (s : Signature rank) (b : Letter rank)

inductive Key (n : Nat) where
  | old (i : Fin n)
  | link (i : Fin n) (j : Nat)
  | gate (j : Nat)
  deriving DecidableEq

def value : Key n → Tree rank
  | .old i => low s b i
  | .link i j => fixed s b i j
  | .gate j => special s b j

theorem add_g (u : Word rank) (t : Tree rank) :
    applyWord u (next s.g t) = applyWord (u ++ [s.g]) t := (apply_append u [s.g] t).symm

theorem unique (ne : s.g ≠ b) {x y : Key n} {u v : Word rank}
    (eq : applyWord u (value s b x) = applyWord v (value s b y)) : x = y := by
  cases x <;> cases y <;> simp only [value,fixed,special,add_g] at eq
  · exact congrArg _ (low_unique s b ne eq)
  · exact (low_other s b ne eq).elim
  · exact (low_other s b ne eq).elim
  · exact (low_other s b ne eq.symm).elim
  · obtain ⟨i,j⟩ := tail_unique s b ne eq
    rw [Fin.ext (Nat.succ.inj i),j]
  · have := (tail_unique s b ne eq).1; contradiction
  · exact (low_other s b ne eq.symm).elim
  · have := (tail_unique s b ne eq).1; contradiction
  · exact congrArg _ (tail_unique s b ne eq).2

end JCA.PairWords
