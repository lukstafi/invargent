import JCA.TwoVars.ShortConfluence

namespace JCA.TwoVars.ShortLean
open Chains TwoRigid

variable {C S : Type} (P : Spec C S)

def Family (c : C) (t : Raw C S) :=
  t = test c ∨ t = port false c ∨ t = port true c

theorem family {c : C} {u : Raw C S} :
    Equates (rules P false) u (test c) ↔ Family c u := by
  rw [equates_iff]
  constructor
  · intro h
    cases u with
    | fork => cases h
    | leaf a =>
      cases a with
      | emit b t =>
        cases h
        cases b
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
      | test i t =>
        cases i <;> cases h
        exact .inl rfl
      | _ => cases h
  · rintro (rfl|rfl|rfl) <;> rfl

theorem disjoint {c d : C} {u : Raw C S} (h : Family c u) (g : Family d u) : c = d := by
  rcases h with rfl|rfl|rfl <;> rcases g with e|e|e <;> cases e <;> rfl

theorem leaf_iff {a b : Symbol C S} :
    Equates (rules P false) (.leaf a) (.leaf b) ↔
      a = b ∨ ∃ c, Family c (.leaf a) ∧ Family c (.leaf b) := by
  constructor
  · rw [equates_iff]
    intro h
    by_cases h₁ : ∃ c, Family c (.leaf a)
    · obtain ⟨c,k⟩ := h₁
      exact .inr ⟨c,k,(family P).mp ((equates_iff P).mpr
        (h.symm.trans (invariant P ((family P).mpr k))))⟩
    by_cases h₂ : ∃ c, Family c (.leaf b)
    · obtain ⟨c,k⟩ := h₂
      exact (h₁ ⟨c,(family P).mp ((equates_iff P).mpr
        (h.trans (invariant P ((family P).mpr k))))⟩).elim
    have fixed (d : Symbol C S) (n : ¬ ∃ c, Family c (.leaf d)) :
        normal P false (.leaf d) = .leaf d := by
      cases d with
      | emit i c =>
        cases i
        · exact (n ⟨c,.inr (.inl rfl)⟩).elim
        · exact (n ⟨c,.inr (.inr rfl)⟩).elim
      | test i _ => cases i <;> rfl
      | _ => rfl
    rw [fixed a h₁,fixed b h₂] at h
    exact .inl (Data.leaf.inj h)
  · rintro (rfl|⟨c,h,g⟩)
    · exact .refl _
    · exact .trans ((family P).mpr h) (.symm ((family P).mpr g))

theorem fork_iff {x y u v : Raw C S} :
    Equates (rules P false) (.fork x y) (.fork u v) ↔
      Equates (rules P false) x u ∧ Equates (rules P false) y v := by
  simp only [equates_iff,normal,join,Data.fork.injEq]

theorem left_length : (rules P false).length = 2 * P.machine.constants.items.length := by
  simp only [rules,Bool.false_eq_true,if_false,aliases,List.length_flatMap,List.length_cons,
    List.length_nil]
  change (P.machine.constants.items.map (Function.const C 2)).sum = _
  rw [List.map_const,List.sum_replicate_nat,Nat.mul_comm]

theorem right_length : (rules P true).length =
    3 * P.machine.constants.items.length + P.machine.states.items.length ^ 2 := by
  simp only [rules,if_true,List.length_append,leaves,transitions,List.length_flatMap,
    List.length_map,List.length_cons,List.length_nil]
  change (P.machine.constants.items.map (Function.const C 3)).sum +
    (P.machine.states.items.map (Function.const S P.machine.states.items.length)).sum = _
  rw [List.map_const,List.map_const,List.sum_replicate_nat,List.sum_replicate_nat,
    Nat.mul_comm _ 3,Nat.pow_two]

end JCA.TwoVars.ShortLean
