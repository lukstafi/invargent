import JCA.TreeTest.Rules
import JCA.Chains.Input

/- Retaining old representatives before considering new candidates keeps
   every proper subtree of a representative in the same table. -/
namespace JCA.TreeTest.Machine
open Chains

variable {C S : Type} (M : Machine C S) [DecidableEq S]

omit [DecidableEq S] in
theorem children {xs : Table C S} {s : S} {l r : Data C}
    (h : (s,.fork l r) ∈ M.candidates xs) : l ∈ xs.map Prod.snd ∧ r ∈ xs.map Prod.snd := by
  rcases (M.mem_candidates ..).mp h with ⟨_,h⟩ | ⟨u,hu,v,hv,he⟩
  · cases h
  · obtain ⟨hl,hr⟩ := Data.fork.inj (congrArg Prod.snd he)
    exact ⟨List.mem_map.mpr ⟨_,hu,hl⟩,List.mem_map.mpr ⟨_,hv,hr⟩⟩

theorem closed_run (k : Nat) : ClosedList ((M.run k).map Prod.snd) := by
  induction k with
  | zero => simp [ClosedList,run]
  | succ k ih =>
    intro l r h
    obtain ⟨⟨s,t⟩,he,eq⟩ := List.mem_map.mp h
    change t = .fork l r at eq
    subst t
    have keep {v : Data C} (mem : v ∈ (M.run k).map Prod.snd) :
        v ∈ (M.run (k+1)).map Prod.snd := by
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
      exact List.mem_map.mpr ⟨_,M.retain k ha,rfl⟩
    rcases M.mem_round he with old | new
    · exact (ih l r (List.mem_map.mpr ⟨_,old,rfl⟩)).imp keep keep
    · exact (M.children new).imp keep keep

def witnesses := M.table.map Prod.snd

theorem closed_witnesses : ClosedList M.witnesses := by
  rw [witnesses,table_eq]
  exact M.closed_run _

theorem length_witnesses : M.witnesses.length ≤ M.states.items.length := by
  rw [witnesses,List.length_map]
  exact M.length_table

theorem representative_mem_witnesses {s : S} {t : Data C}
    (h : M.representative s = some t) : t ∈ M.witnesses :=
  List.mem_map.mpr ⟨_,M.representative_mem h,rfl⟩

/-- One shared subterm table covering both sides of every ground rule. -/
def ground := M.witnesses ++ (M.candidates M.table).map Prod.snd

theorem closed_ground : ClosedList M.ground := by
  intro l r h
  have both : l ∈ M.witnesses ∧ r ∈ M.witnesses := by
    rcases List.mem_append.mp h with old | new
    · exact M.closed_witnesses l r old
    · obtain ⟨⟨s,t⟩,he,eq⟩ := List.mem_map.mp new
      change t = .fork l r at eq
      subst t
      exact M.children he
  exact both.imp (List.mem_append_left _) (List.mem_append_left _)

theorem cover_rules (e : Hyp C) (h : e ∈ M.rules) : e.1 ∈ M.ground ∧ e.2 ∈ M.ground := by
  obtain ⟨_,hp,_,hr,rfl⟩ := (M.mem_rules _).mp h
  exact ⟨List.mem_append_right _ (List.mem_map.mpr ⟨_,hp,rfl⟩),
    List.mem_append_left _ (M.representative_mem_witnesses hr)⟩

theorem length_candidates :
    (M.candidates M.table).length ≤ M.constants.items.length + M.states.items.length ^ 2 := by
  rw [candidates,List.length_append,List.length_map,Nat.pow_two]
  apply Nat.add_le_add_left
  refine Nat.le_trans (Binary.Graph.length_flatMap _ _ M.table.length ?_)
    (Nat.mul_le_mul M.length_table M.length_table)
  intro l _
  simp

theorem length_rules :
    M.rules.length ≤ M.constants.items.length + M.states.items.length ^ 2 :=
  Nat.le_trans (List.length_filterMap_le _ _) M.length_candidates

theorem length_ground :
    M.ground.length ≤ M.states.items.length + (M.constants.items.length + M.states.items.length ^ 2) := by
  rw [ground,List.length_append,List.length_map]
  exact Nat.add_le_add M.length_witnesses M.length_candidates

end JCA.TreeTest.Machine
