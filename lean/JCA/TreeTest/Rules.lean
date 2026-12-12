import JCA.TreeTest.Reachable

/- Each leaf and each fork of two representatives has a ground
   equation leading to the representative of its resulting state.
   The generated congruence coincides with equality of states. -/
namespace JCA.TreeTest.Machine
open Chains

variable {C S : Type} (M : Machine C S) [DecidableEq S]

def rulesFrom (xs : Table C S) : List (Hyp C) :=
  (M.candidates xs).filterMap fun e =>
    (fun r => (e.2,r)) <$> (pick xs e.1).map Prod.snd

def rules := M.rulesFrom M.table

theorem mem_rules (e : Hyp C) :
    e ∈ M.rules ↔ ∃ p ∈ M.candidates M.table, ∃ r,
      M.representative p.1 = some r ∧ (p.2,r) = e := by
  unfold rules rulesFrom
  simp only [List.mem_filterMap,Option.map_eq_some,representative]

theorem valid_rules (e : Hyp C) (h : e ∈ M.rules) : M.eval e.1 = M.eval e.2 := by
  obtain ⟨p,hp,r,hr,rfl⟩ := (M.mem_rules _).mp h
  exact (M.valid_candidates M.valid_table p hp).trans (M.eval_representative hr).symm

theorem sound {u v : Data C} (h : Equates M.rules u v) : M.eval u = M.eval v := by
  induction h with
  | refl => rfl
  | hyp e he => exact M.valid_rules e he
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | fork _ _ ih jh => simp only [eval,ih,jh]

theorem normalize (t : Data C) {r : Data C} (hr : M.representative (M.eval t) = some r) :
    Equates M.rules t r := by
  induction t generalizing r with
  | leaf c =>
    have h : (M.leaf c, Data.leaf c) ∈ M.candidates M.table :=
      (M.mem_candidates ..).mpr (.inl ⟨c,rfl⟩)
    exact .hyp (.leaf c,r) ((M.mem_rules _).mpr ⟨_,h,_,hr,rfl⟩)
  | fork u v ihu ihv =>
    obtain ⟨a,ha⟩ := M.represented u
    obtain ⟨b,hb⟩ := M.represented v
    have h : (M.eval (.fork u v), Data.fork a b) ∈ M.candidates M.table :=
      (M.mem_candidates ..).mpr
        (.inr ⟨_,M.representative_mem ha,_,M.representative_mem hb,rfl⟩)
    exact .trans (.fork (ihu ha) (ihv hb))
      (.hyp (.fork a b,r) ((M.mem_rules _).mpr ⟨_,h,_,hr,rfl⟩))

/-- This finite ground presentation tests equality of automaton states
    for all trees over the original signature. -/
theorem equates_iff (u v : Data C) :
    Equates M.rules u v ↔ M.eval u = M.eval v := by
  refine ⟨M.sound,fun he => ?_⟩
  obtain ⟨r,hr⟩ := M.represented u
  exact .trans (M.normalize u hr) (.symm (M.normalize v (he ▸ hr)))

end JCA.TreeTest.Machine
