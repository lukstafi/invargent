import JCA.Words.Switch

namespace JCA.Words.Switch
open GuardVar
variable {A X B : Type} {a b : A}
    (diff : a ≠ b) (τ : GuardVar A X B → List A)

theorem eval_bits (c : List (B × Bool)) :
    eval τ (c.map fun l => .inr (bit l)) = c.flatMap (fun l => τ (.bit l)) := by
  induction c <;> simp_all

include diff

theorem read_clause (c : List (B × Bool)) (ok : Satisfies τ (clause a b c)) :
    ∃ l ∈ c, decode τ l.1 = l.2 := by
  simp only [clause,Satisfies,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_singleton,eval_bits,eval_letter,eval_var,eval_nil,List.append_nil] at ok
  have all (l) (m : l ∈ c) := (read diff τ l (ok.1 l m)).1
  apply Classical.byContradiction
  intro none
  have empty : c.flatMap (fun l => τ (.bit l)) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    obtain ⟨l,m,mem⟩ := List.mem_flatMap.mp h
    rw [all l m,mark,if_neg (fun eq => none ⟨l,m,eq⟩)] at mem
    contradiction
  exact List.noConfusion (empty.symm.trans ok.2)

theorem read_part (g : Guard A X B) (side : Bool) (e : Expr A X)
    (ok : Satisfies τ (check a b g.cond))
    (h : Satisfies τ (part g side e)) (on : decode τ g.cond.1 = g.cond.2) :
    eval (fun x => τ (.original x)) e = τ (.common g) := by
  obtain ⟨p,q⟩ := read diff τ g.cond ok
  simp only [mark,on,if_true] at p q
  simp [part,Satisfies,lift_eval,p,q] at h
  rw [h.1,empty diff h.2.1 h.2.2,List.nil_append]

theorem read_row (g : Guard A X B) (ok : Satisfies τ (row a b g)) :
    g.Holds (fun x => τ (.original x)) (decode τ) := by
  simp only [Satisfies,row,List.forall_mem_append] at ok
  intro on
  exact (read_part diff τ g _ _ ok.1.1 ok.1.2 on).trans
    (read_part diff τ g _ _ ok.1.1 ok.2 on).symm

theorem extract {cs : CNF B} {gs : List (Guard A X B)} {es : System A X}
    (ok : Satisfies τ (guardSystem a b cs gs es)) :
    Guarded (fun x => τ (.original x)) (decode τ) cs gs es := by
  simp only [guardSystem,Satisfies,List.forall_mem_append,List.forall_mem_flatMap] at ok
  exact ⟨fun c m => read_clause diff τ c (ok.1.1 c m),
    fun g m => read_row diff τ g (ok.1.2 g m),(plain_iff τ es).mp ok.2⟩

end JCA.Words.Switch
