import JCA.Words.Normalize

namespace JCA.Words
open Normalize

variable {A X : Type}

def pool (es : System A X) : List X :=
  (es.flatMap fun e => e.1 ++ e.2).filterMap Sum.getRight?

theorem pool_bound (es : System A X) : (pool es).length ≤ symbols es := by
  apply Nat.le_trans (List.length_filterMap_le ..)
  induction es <;> simp_all [symbols,Nat.add_assoc]

variable [DecidableEq X]

namespace Number

/-- The first occurrence of each name supplies its index. Only the
    occurrences of names outside the supplied list are dropped. -/
def expr (xs : List X) (e : Expr A X) : Expr A (Fin xs.length) :=
  e.filterMap fun
    | .inl a => some (.inl a)
    | .inr x => (xs.finIdxOf? x).map Sum.inr

def names (xs : List X) (τ : Fin xs.length → List A) (x : X) :=
  ((xs.finIdxOf? x).map τ).getD []

theorem read (xs : List X) (τ : Fin xs.length → List A) (e : Expr A X) :
    eval τ (expr xs e) = eval (names xs τ) e := by
  induction e with
  | nil => rfl
  | cons a e ih =>
    unfold expr at *
    cases a with
    | inl a => simp [ih]
    | inr x => cases eq : xs.finIdxOf? x <;> simp [names,eq,ih]

def Covers (xs : List X) (e : Expr A X) := ∀ x, Sum.inr x ∈ e → x ∈ xs

theorem write (xs : List X) (σ : X → List A) {e : Expr A X} (h : Covers xs e) :
    eval (fun i => σ xs[i]) (expr xs e) = eval σ e ∧ (expr xs e).length = e.length := by
  induction e with
  | nil => exact ⟨rfl,rfl⟩
  | cons a e ih =>
    obtain ⟨val,len⟩ := ih (fun x m => h x (.tail _ m))
    unfold expr at *
    simp at val
    cases a with
    | inl a => simp [val,len]
    | inr x =>
      cases eq : xs.finIdxOf? x with
      | none => exact ((List.finIdxOf?_eq_none_iff.mp eq) (h x (.head _))).elim
      | some i =>
        have found := (List.finIdxOf?_eq_some_iff.mp eq).1
        simp at found
        simp [eq,val,len,found]

omit [DecidableEq X] in
theorem covers {es : System A X} {e : Expr A X × Expr A X} (m : e ∈ es) :
    Covers (pool es) e.1 ∧ Covers (pool es) e.2 := by
  have both : Covers (pool es) (e.1 ++ e.2) := by
    intro x h
    exact List.mem_filterMap.mpr ⟨.inr x,List.mem_flatMap.mpr ⟨_,m,h⟩,rfl⟩
  exact ⟨fun x h => both x (List.mem_append_left _ h),
    fun x h => both x (List.mem_append_right _ h)⟩

end Number

def number (es : System A X) : System A (Fin (pool es).length) :=
  es.map fun e => (Number.expr (pool es) e.1,Number.expr (pool es) e.2)

theorem number_iff (es : System A X) : Solvable (number es) ↔ Solvable es := by
  simp only [Solvable,Satisfies,number,List.forall_mem_map]
  constructor
  · rintro ⟨τ,h⟩
    refine ⟨Number.names _ τ,fun e m => ?_⟩
    rw [← Number.read,← Number.read]
    exact h e m
  · rintro ⟨σ,h⟩
    refine ⟨fun i => σ (pool es)[i],fun e m => ?_⟩
    rw [(Number.write _ σ (Number.covers m).1).1,(Number.write _ σ (Number.covers m).2).1]
    exact h e m

theorem number_count (es : System A X) :
    (number es).length = es.length ∧ symbols (number es) = symbols es := by
  refine ⟨List.length_map _,?_⟩
  simp only [symbols,number,List.map_map,Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e m
  obtain ⟨lhs,rhs⟩ := Number.covers m
  rw [(Number.write _ (fun _ => []) lhs).2,(Number.write _ (fun _ => []) rhs).2]

end JCA.Words
