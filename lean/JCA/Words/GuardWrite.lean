import JCA.Words.GuardRead

namespace JCA.Words.Switch
open GuardVar
variable {A X B : Type} (a b : A) (σ : X → List A) (v : B → Bool)

/-- The clause slack takes the contributions of all true literals
    except the first. An enabled guard uses its left side as the
    common suffix. A disabled guard uses the empty word. -/
def encode : GuardVar A X B → List A
  | .original x => σ x
  | .bit l => mark a b v l
  | .flip l => mark b a v l
  | .slack c => (c.flatMap (mark a b v)).drop 2
  | .common g => if v g.cond.1 = g.cond.2 then eval σ g.lhs else []
  | .rest g side => if v g.cond.1 = g.cond.2 then []
      else eval σ (if side then g.rhs else g.lhs)

theorem write_check (l : B × Bool) : Satisfies (encode a b σ v) (check a b l) := by
  obtain ⟨x,y⟩ := l
  cases y <;> cases h : v x <;> simp [Satisfies,check,encode,mark,h]

theorem some_true (c : List (B × Bool)) (ok : ∃ l ∈ c, v l.1 = l.2) :
    c.flatMap (mark a b v) = a :: b :: (c.flatMap (mark a b v)).drop 2 := by
  induction c with
  | nil => simp at ok
  | cons l c ih =>
    rw [List.flatMap_cons,mark]
    split
    · rfl
    · next miss =>
      simp only [List.nil_append]
      apply ih
      obtain ⟨h,m,eq⟩ := ok
      exact ⟨h,(List.mem_cons.mp m).resolve_left (fun e => miss (e ▸ eq)),eq⟩

theorem write_clause (c : List (B × Bool)) (ok : ∃ l ∈ c, v l.1 = l.2) :
    Satisfies (encode a b σ v) (clause a b c) := by
  simp only [clause,Satisfies,List.forall_mem_append,List.forall_mem_flatMap,
    List.forall_mem_singleton,eval_bits,eval_letter,eval_var,eval_nil,List.append_nil]
  exact ⟨fun l _ => write_check a b σ v l,some_true a b v c ok⟩

theorem write_row (g : Guard A X B) (ok : g.Holds σ v) :
    Satisfies (encode a b σ v) (row a b g) := by
  simp only [row,Satisfies,List.forall_mem_append]
  refine ⟨⟨write_check a b σ v _,?_⟩,?_⟩
  all_goals
    by_cases h : v g.cond.1 = g.cond.2
    · simp [Satisfies,part,lift_eval,encode,mark,h,ok h]
    · simp [Satisfies,part,lift_eval,encode,mark,h]

theorem extend {cs : CNF B} {gs : List (Guard A X B)} {es : System A X}
    (ok : Guarded σ v cs gs es) : Satisfies (encode a b σ v) (guardSystem a b cs gs es) := by
  simp only [guardSystem,Satisfies,List.forall_mem_append,List.forall_mem_flatMap]
  exact ⟨⟨fun c m => write_clause a b σ v c (ok.1 c m),
    fun g m => write_row a b σ v g (ok.2.1 g m)⟩,(plain_iff _ es).mpr ok.2.2⟩

end JCA.Words.Switch
