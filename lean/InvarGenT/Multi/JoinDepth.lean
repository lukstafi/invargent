import InvarGenT.Multi.ForcedJoin

/- A fan of positive observations can force many nested joins even in
   the presence of arbitrarily many meets. -/
namespace InvarGenT.Lattice.Multi
variable {p : Order}

def joinDepth : Tree p → Nat
  | .meet l r => max (joinDepth l) (joinDepth r)
  | .join l r => max (joinDepth l) (joinDepth r) + 1
  | _ => 0

namespace Probes

def hits (vs : List (Point p)) (t : Tree p) := vs.countP (fun v => v.val t)

private theorem meet_bound (vs : List (Point p)) (l r : Tree p) :
    hits vs (.meet l r) ≤ hits vs l ∧ hits vs (.meet l r) ≤ hits vs r := by
  induction vs with
  | nil => exact ⟨Nat.le_refl 0,Nat.le_refl 0⟩
  | cons v vs ih =>
    simp only [hits,List.countP_cons] at *
    have eq : v.val (.meet l r) = (v.val l && v.val r) := rfl
    rw [eq]
    cases v.val l <;> cases v.val r <;> simp <;> omega

private theorem join_bound (vs : List (Point p)) (l r : Tree p) :
    hits vs (.join l r) ≤ hits vs l + hits vs r := by
  induction vs with
  | nil => exact Nat.le_refl 0
  | cons v vs ih =>
    simp only [hits,List.countP_cons] at *
    have eq : v.val (.join l r) = (v.val l || v.val r) := rfl
    rw [eq]
    cases v.val l <;> cases v.val r <;> simp <;> omega

/-- Each leaf that excludes the negative point accepts at most one
    probe. At a meet one child must exclude that point. At a join both
    children do, and their accepted sets can be combined. -/
theorem bound (v : Point p) (vs : List (Point p))
    (gen : ∀ i, ¬ v.val (.gen i) → hits vs (.gen i) ≤ 1)
    (name : ∀ x, ¬ v.val (.name x) → hits vs (.name x) ≤ 1)
    (t : Tree p) (no : ¬v.val t) : hits vs t ≤ 2 ^ joinDepth t := by
  induction t with
  | gen i => exact gen i no
  | name x => exact name x no
  | top => exact (no rfl).elim
  | bot =>
    change vs.countP (fun _ => false) ≤ 1
    rw [List.countP_false]
    exact Nat.zero_le _
  | meet l r ih jh =>
    rw [joinDepth]
    have m := meet_bound vs l r
    by_cases yes : v.val l
    · have n : ¬ v.val r := fun h => no (Bool.and_eq_true_iff.mpr ⟨yes,h⟩)
      exact Nat.le_trans (Nat.le_trans m.2 (jh n)) (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
    · exact Nat.le_trans (Nat.le_trans m.1 (ih yes)) (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  | join l r ih jh =>
    rw [joinDepth,Nat.pow_succ,Nat.mul_two]
    refine Nat.le_trans (join_bound vs l r) (Nat.add_le_add ?_ ?_)
    · exact Nat.le_trans (ih fun h => no (Bool.or_eq_true_iff.mpr (.inl h)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
    · exact Nat.le_trans (jh fun h => no (Bool.or_eq_true_iff.mpr (.inr h)))
        (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))

end Probes

namespace Coupled
open Probes AlwaysLe

private def tests : List (Point schema) :=
  [first ⟨0,by decide⟩,first ⟨1,by decide⟩,first ⟨2,by decide⟩]

theorem required_depth {r : Reading} {t : Terms schema} (ok : forced.Works r t) :
    2 ≤ joinDepth (t 0) := by
  obtain ⟨lower,upper,_⟩ := (forced_iff ..).mp ok
  have no : ¬ maxOutside.val (t 0) :=
    fun h => (by decide : ¬maxOutside.val lo) (upper maxOutside.atBit maxOutside.env h)
  have mass : hits tests (t 0) = 3 := by
    change hits tests (t 0) = tests.length
    rw [hits,List.countP_eq_length]
    simp [tests,List.forall_mem_cons]
    simpa only [lo,A,B,C,join_left,gen_left,and_assoc] using lower
  have lim := bound maxOutside tests (by decide) (fun _ h => (h rfl).elim) _ no
  have bigger : 2 < 2 ^ joinDepth (t 0) := by omega
  apply Nat.le_of_not_lt
  intro small
  exact (Nat.not_le_of_gt bigger)
    (Nat.pow_le_pow_right (n:=2) (by decide) (show joinDepth (t 0) ≤ 1 from by omega))

theorem depth_attained : joinDepth lo = 2 := rfl

end Coupled
end InvarGenT.Lattice.Multi
