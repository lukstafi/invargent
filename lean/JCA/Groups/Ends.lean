import JCA.Groups.Read

namespace JCA.Groups
open Words
variable {S : Type} {rank : S → Nat} {n : Nat}

/-- A genuine data input ends in g. The jth extra input of group i
    ends in b gⁱ b, preceded by j copies of g. -/
def label (s : Signature rank) (b : Letter rank) (i : Fin n) (j : Nat) :=
  List.replicate j s.g ++ b :: (List.replicate i.val s.g ++ [b])

def suffix (s : Signature rank) (b : Letter rank) (i : Fin n) (u : Port i) :=
  if u.val = 0 then [s.g] else label s b i u.val

variable (s : Signature rank) (b : Letter rank)

theorem label_inj (i : Fin n) {j k} (eq :
    applyWord (label s b i j) s.base = applyWord (label s b i k) s.base) : j = k := by
  have := congrArg List.length (right_cancel s.base eq)
  simp [label] at this
  omega

private theorem split_run {A : Type} {g b : A} (ne : g ≠ b) {i j : Nat} (u v : List A)
    (eq : List.replicate i g ++ b :: u = List.replicate j g ++ b :: v) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => simp [List.replicate_succ,Ne.symm ne] at eq
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ,ne] at eq
    | succ j =>
      simp only [List.replicate_succ,List.cons_append,List.cons.injEq,true_and] at eq
      exact congrArg Nat.succ (ih eq)

variable (ne : s.g ≠ b)
include ne

theorem separate (u v : List (Letter rank)) (i x : Fin n) (j : Nat) (k : Port x)
    (eq : applyWord u (applyWord (label s b i j) s.base) =
      applyWord v (applyWord (suffix s b x k) s.base)) : i = x := by
  rw [← apply_append,← apply_append] at eq
  have ending := congrArg List.reverse (right_cancel s.base eq)
  unfold suffix at ending
  split at ending
  · simp [label,Ne.symm ne] at ending
  · simp only [label,List.reverse_append,List.reverse_cons,List.reverse_replicate,
      List.reverse_nil,List.nil_append,List.cons_append,List.append_assoc,
      List.cons.injEq,true_and] at ending
    exact Fin.ext (split_run ne _ _ ending)

end JCA.Groups
