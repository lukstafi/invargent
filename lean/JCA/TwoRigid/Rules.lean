import JCA.TwoRigid.RuleList

/- The two readings are complete invariants of their respective ground
   congruences, including on arbitrary trees built from internal markers. -/
namespace JCA.TwoRigid.Spec
open Chains
variable {C S : Type} (P : Spec C S)

private theorem fixed_output (b : Bool) (t : Data C) :
    P.read true (dst b t) = dst b t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change P.join true (P.read true (dst b l)) (P.read true (dst b r)) =
      .fork (dst b l) (dst b r)
    rw [ih,jh]
    cases l <;> rfl

private theorem fixed_atom (side : Bool) (a : Symbol C S) :
    P.read side (P.atom side a) = P.atom side a := by
  cases side <;> cases a <;> first | rfl | exact P.fixed_output _ _

theorem valid_rules (side : Bool) (e : Hyp (Symbol C S)) (h : e ∈ P.rules side) :
    P.read side e.1 = P.read side e.2 := by
  cases side with
  | false =>
    rcases (P.rules_left _).mp h with ⟨a,_,rfl⟩|⟨b,i,rfl⟩
    · exact (P.fixed_atom _ a).symm
    · simp [okRule,read,atom,join,left]
  | true =>
    rcases (P.rules_right _).mp h with ⟨a,_,rfl⟩|⟨i,s,t,rfl⟩
    · exact (P.fixed_atom _ a).symm
    · simp [checkRule,read,atom,join,right]

theorem equates_read (side : Bool) {s t : Raw C S}
    (h : Equates (P.rules side) s t) : P.read side s = P.read side t := by
  induction h with
  | refl => rfl
  | hyp e he => exact P.valid_rules side e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | fork _ _ ih jh => rw [read,read,ih,jh]

theorem normalize_leaf (side : Bool) (a : Symbol C S) :
    Equates (P.rules side) (.leaf a) (P.atom side a) := by
  have port (x : Symbol C S) (h : x ∈ P.ports) :
      Equates (P.rules side) (.leaf x) (P.atom side x) :=
    .hyp (P.portRule side x) (List.mem_append_left _ (List.mem_map.mpr ⟨x,h,rfl⟩))
  cases a with
  | test i c => exact port _ (P.mem_test i c)
  | emit b c => exact port _ (P.mem_emit b c)
  | plain b i c => exact port _ (P.mem_plain b i c)
  | _ => exact .refl _

theorem normalize_join (side : Bool) (x y : Raw C S) :
    Equates (P.rules side) (.fork x y) (P.join side x y) := by
  cases side with
  | false =>
    rw [join,if_neg (by decide)]
    unfold left
    split
    · rename_i b i c j
      split
      · rename_i eq
        obtain ⟨rfl,rfl⟩ := eq
        exact .hyp (okRule b i) ((P.rules_left _).mpr (.inr ⟨b,i,rfl⟩))
      · exact .refl _
    · exact .refl _
  | true =>
    rw [join,if_pos rfl]
    unfold right
    split
    · rename_i i s j t
      split
      · rename_i eq
        cases eq
        exact .hyp (P.checkRule i s t) ((P.rules_right _).mpr (.inr ⟨i,s,t,rfl⟩))
      · exact .refl _
    · exact .refl _

theorem normalize (side : Bool) (t : Raw C S) :
    Equates (P.rules side) t (P.read side t) := by
  induction t with
  | leaf a => exact P.normalize_leaf side a
  | fork l r ih jh => exact .trans (.fork ih jh) (P.normalize_join side _ _)

theorem equates_iff (side : Bool) (s t : Raw C S) :
    Equates (P.rules side) s t ↔ P.read side s = P.read side t := by
  refine ⟨P.equates_read side,fun h => ?_⟩
  exact .trans (P.normalize side s) (.symm (h.symm ▸ P.normalize side t))

end JCA.TwoRigid.Spec
