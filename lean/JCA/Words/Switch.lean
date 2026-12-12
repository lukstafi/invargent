import JCA.Words.GuardSyntax

namespace JCA.Words.Switch
open GuardVar
variable {A X B : Type} {a b : A}

/-- A split after one letter would give ba in the opposite order. -/
theorem split (diff : a ≠ b) {u v : List A}
    (fwd : u ++ v = [a,b]) (rev : v ++ u = [a,b]) :
    (u = [] ∧ v = [a,b]) ∨ (u = [a,b] ∧ v = []) := by
  cases u with
  | nil => exact .inl ⟨rfl,fwd⟩
  | cons x xs =>
    cases v with
    | nil => exact .inr ⟨rev,rfl⟩
    | cons y ys =>
      simp only [List.cons_append,List.cons.injEq] at fwd rev
      have len := congrArg List.length fwd.2
      simp at len
      obtain rfl := List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
      exact (diff (rev.1.symm.trans (List.cons.inj fwd.2).1)).elim

theorem empty (diff : a ≠ b) {r : List A}
    (p : r ++ [a,b] = [a,b] ++ r) (q : r ++ [b,a] = [b,a] ++ r) : r = [] := by
  cases r with
  | nil => rfl
  | cons x xs => exact (diff ((List.cons.inj p).1.symm.trans (List.cons.inj q).1)).elim

def mark (a b : A) (v : B → Bool) (l : B × Bool) := if v l.1 = l.2 then [a,b] else []

def decode (τ : GuardVar A X B → List A) (x : B) := !(τ (.bit (x,true))).isEmpty

theorem read (diff : a ≠ b) (τ : GuardVar A X B → List A) (l : B × Bool)
    (ok : Satisfies τ (check a b l)) :
    τ (.bit l) = mark a b (decode τ) l ∧ τ (.flip l) = mark b a (decode τ) l := by
  simp only [Satisfies,check,List.forall_mem_cons,List.forall_mem_nil,and_true,
    eval_var,eval_letter,eval_nil,List.append_nil] at ok
  obtain ⟨p,q,r⟩ := ok
  rcases split diff p q with ⟨h,k⟩ | ⟨h,k⟩
  all_goals
    rw [h] at r
    obtain ⟨x,y⟩ := l
    cases y <;> simp at k <;> simp [mark,decode,h,k] at r ⊢ <;> first | exact r | exact r.symm

theorem lift_eval (τ : GuardVar A X B → List A) (e : Expr A X) :
    eval τ (lift e) = eval (fun x => τ (.original x)) e := by
  induction e with
  | nil => rfl
  | cons l e ih =>
    unfold lift at *
    cases l <;> simp [ih]

theorem plain_iff (τ : GuardVar A X B → List A) (es : System A X) :
    Satisfies τ (plain es) ↔ Satisfies (fun x => τ (.original x)) es := by
  simp only [Satisfies,plain,List.forall_mem_map,lift_eval]

end JCA.Words.Switch
