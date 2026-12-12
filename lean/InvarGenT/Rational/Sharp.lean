import InvarGenT.Rational.Improved
import InvarGenT.Rational.TypedCover
import InvarGenT.Rational.Separation
import InvarGenT.Rational.NamedControls

namespace InvarGenT.Rational

theorem Axis.arch_subsort (A : Axis) (arch : A.Archimedean) : A.Q.Archimedean :=
  fun ε pos => arch (A.embed ε) pos

theorem Axis.annihilate (A : Axis) (arch : A.Archimedean) (x : A.V) :
    (∀ i, ¬ A.le (A.cast 1) (A.mul i x)) ↔ x = A.cast 0 := by
  constructor
  · intro all
    apply A.antisymm
    · apply Classical.byContradiction
      intro pos
      obtain ⟨d,_,hit⟩ := arch x pos
      exact all d hit
    · apply Classical.byContradiction
      intro neg
      have pos : A.Pos (A.neg x) := by
        unfold Pos
        rw [← A.reverse,A.neg_cast,Int.neg_zero,A.neg_neg]
        exact neg
      obtain ⟨d,_,hit⟩ := arch (A.neg x) pos
      rw [Axis.neg,A.mul_mul] at hit
      exact all _ hit
  · rintro rfl i
    rw [A.mul_cast,Int.mul_zero,A.cast_le]; decide

namespace Controls

/-- Every individual strict comparison has a neighborhood. Intersecting
    them over all integers can leave only irrational points. -/
def narrow : Query Unit :=
  .allShared (I := Int) (.lt (fun (_,i) _ => i)
    (.times (.var (.int 0)) (.plus square (.whole (-2)))) (.whole 1))

theorem narrow_iff (M : Numbers) (arch : M.Archimedean) :
    narrow.Sat M ↔ (root 2).Sat M := by
  unfold Query.Sat
  apply exists_congr
  intro σ
  apply exists_congr
  intro ρ
  rw [narrow,Query.holds_allShared,root,Query.holds_eq,Term.whole_eval]
  change _ ↔ M.prod (ρ 0) (ρ 0) = M.cast 2
  have test (i : Int) :
      (Query.lt (fun (u : Unit × Int) _ => u.2)
          (.times (.var (.int 0)) (.plus square (.whole (-2)))) (.whole 1)).holds M ρ (σ,i) ↔
        ¬ M.le (M.cast 1) (M.mul i (M.sub (M.prod (ρ 0) (ρ 0)) (M.cast 2))) := by
    rw [Query.holds_lt,Term.whole_eval]
    simp only [Term.eval,Ref.eval,Term.whole_eval,M.prod_cast,Axis.sub,M.neg_cast]
    rfl
  simp only [test]
  rw [M.annihilate arch]
  have subtract (a b : M.V) : M.sub a b = M.cast 0 ↔ a = b := by
    constructor
    · intro zero
      have c := M.chain a b (M.cast 0)
      rw [zero,M.zero_left] at c
      have zs (x : M.V) : M.sub x (M.cast 0) = x := by
        rw [Axis.sub,M.neg_cast,Int.neg_zero,M.zero]
      rwa [zs,zs,eq_comm] at c
    · rintro rfl; exact M.add_neg _
  exact subtract _ _

theorem infinite_intersection :
    narrow.Sat Q2.model ∧ ¬ narrow.Sat Q2.model.fractions ∧
    narrow.improve .sat = .unknown := by
  refine ⟨(narrow_iff _ Q2.archimedean).mpr Q2.separation.1,?_,by decide⟩
  exact mt (narrow_iff Q2.model.fractions (Q2.model.arch_subsort Q2.archimedean)).mp
    Q2.separation.2.1

/-- The strict part shares its variables with a linear equality. -/
def line : Query Unit := .both
  (.eq noneInt (.plus x y) (.whole 2))
  (.lt noneInt (.whole 0) (.times x y))

theorem on_line (M : Numbers) :
    line.Sat M ∧ line.facts.filter .sat = .unknown ∧ line.improve .sat = .sat := by
  refine ⟨⟨(),fun _ => M.cast 1,?_,?_⟩,by decide,by decide⟩
  · rw [Query.holds_eq,Term.whole_eval]
    exact M.cast_add 1 1
  · rw [Query.holds_lt,Term.whole_eval]
    change ¬ M.le (M.prod (M.cast 1) (M.cast 1)) (M.cast 0)
    rw [M.prod_cast,M.mul_one,M.cast_le]; decide

theorem counter_recovered :
    bounded.neg.facts.filter .sat = .unknown ∧ bounded.neg.improve .sat = .sat ∧
      (root 2).improve .sat = .unknown := by decide

theorem named_recovered (M : Numbers) :
    let p := demand M (.le square (.whole 1))
    (Symbolic.split p).map (fun q =>
      improved M (fun _ => .sat) (Symbolic.route (constants M.fractions) q)) = [.sat] := rfl

end Controls
end InvarGenT.Rational

namespace InvarGenT.Rational.Hidden
open Controls

/-- ∃ y x t. t = Box(x) ∧ x + y = 2 ∧ 0 < x y. -/
def packed : Typed boxes Unit 0 :=
  .someNum (.someNum (.someTree (.both (.eq noneInt t box) (.numeric line))))

theorem packed_recovered (M : Numbers) :
    packed.Sat M ∧ packed.facts.filter .sat = .unknown ∧ packed.improve .sat = .sat ∧
    (hidden (root 2)).neg.improve .unsat = .unknown := by
  let vs := [M.cast 1,M.cast 1]
  let b := box.eval M () (noneInt ()) (fun _ => plain M) vs
  refine ⟨⟨(),[],[],Nat.le_refl _,M.cast 1,M.cast 1,b,?_,?_,?_⟩,by decide,by decide,by decide⟩
  · rw [Typed.holds]
    refine Tree.ext ?_ ?_ ?_
    · rfl
    · intro i h; rfl
    · intro i h; exact (Nat.not_lt_zero i h).elim
  · rw [Query.holds_eq,Term.whole_eval]
    exact M.cast_add 1 1
  · rw [Query.holds_lt,Term.whole_eval]
    change ¬ M.le (M.prod (M.cast 1) (M.cast 1)) (M.cast 0)
    rw [M.prod_cast,M.mul_one,M.cast_le]; decide

end InvarGenT.Rational.Hidden
