import JCA.TinyRigid.RuleBound
import JCA.TinyRigid.Controls

/- Equal word lengths need not give equal coded sizes. The two letters
   in the first-symbol machine occupy consecutive alphabet positions. -/
namespace JCA.TinyRigid.Controls

set_option maxRecDepth 8192 in
theorem cost_false : cost first states letters false = 1986 := by decide

set_option maxRecDepth 8192 in
theorem cost_true : cost first states letters true = 1988 := by decide

private theorem letter_count (w : List Bool) :
    (w.map (cost first states letters)).sum = 1986 * w.length + 2 * w.count true := by
  induction w with
  | nil => simp
  | cons b w ih =>
    cases b <;>
      simp only [List.map_cons,List.sum_cons,List.length_cons,List.count_cons,
        cost_false,cost_true] <;> simp <;> omega

theorem size_by_letters (w : List Bool) :
    (target first states letters w).writtenSize =
      (target first states letters []).writtenSize +
      1986 * w.length + 2 * w.count true := by
  rw [target_exact first states letters w,letter_count,Nat.add_assoc]

theorem unequal (w : List Bool) :
    (input first states letters (true :: w)).nodes =
      (input first states letters (false :: w)).nodes + 2 := by
  rw [input_exact first states letters (true :: w),input_exact first states letters (false :: w)]
  simp only [List.map_cons,List.sum_cons,cost_true,cost_false]
  exact (show ∀ a b : Nat, a + (1988 + b) = a + (1986 + b) + 2 by intros; omega) _ _

end JCA.TinyRigid.Controls
