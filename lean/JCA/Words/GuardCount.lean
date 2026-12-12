import JCA.Words.GuardSyntax

namespace JCA.Words
variable {A X B : Type} (a b : A)
open Normalize

theorem Normalize.symbols_append (es fs : System A X) :
    symbols (es ++ fs) = symbols es + symbols fs := by
  induction es with
  | nil => simp [symbols]
  | cons p es ih => simp [symbols,Nat.add_assoc] at ih ⊢; rw [ih]

namespace Switch

theorem check_count (c : List (B × Bool)) :
    let es : System A (GuardVar A X B) := c.flatMap (check a b)
    es.length = 3 * c.length ∧ symbols es = 12 * c.length := by
  induction c with
  | nil => exact ⟨rfl,rfl⟩
  | cons l c ih =>
    have n : (check (X := X) a b l).length = 3 := rfl
    have s : symbols (check (X := X) a b l) = 12 := rfl
    simp only [List.flatMap_cons,List.length_append,List.length_cons,symbols_append,n,s] at ih ⊢
    omega

theorem clause_count (c : List (B × Bool)) :
    (clause (X := X) a b c).length = 3 * c.length + 1 ∧
      symbols (clause (X := X) a b c) = 13 * c.length + 3 := by
  have h := check_count (X := X) a b c
  simp only [clause,List.length_append,List.length_singleton,symbols_append]
  refine ⟨by omega,?_⟩
  rw [h.2]
  simp [symbols]
  omega

theorem cnf_count (cs : CNF B) :
    let es : System A (GuardVar A X B) := cs.flatMap (clause a b)
    es.length = 3 * cs.flatten.length + cs.length ∧
      symbols es = 13 * cs.flatten.length + 3 * cs.length := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    have := clause_count (X := X) a b c
    simp only [List.flatMap_cons,List.flatten_cons,List.length_append,List.length_cons,
      symbols_append] at ih ⊢
    omega

theorem row_count (g : Guard A X B) :
    (row a b g).length = 9 ∧ symbols (row a b g) = 32 + g.lhs.length + g.rhs.length := by
  refine ⟨rfl,?_⟩
  simp [row,part,check,symbols,lift]
  omega

theorem rows_count (gs : List (Guard A X B)) :
    (gs.flatMap (row a b)).length = 9 * gs.length ∧
      symbols (gs.flatMap (row a b)) = 32 * gs.length + guardSymbols gs := by
  induction gs with
  | nil => exact ⟨rfl,rfl⟩
  | cons g gs ih =>
    have := row_count a b g
    simp only [List.flatMap_cons,List.length_append,List.length_cons,symbols_append,guardSymbols,
      List.map_cons,List.sum_cons] at ih ⊢
    omega

end Switch

theorem guard_count (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :
    (guardSystem a b cs gs es).length =
      3 * cs.flatten.length + cs.length + 9 * gs.length + es.length ∧
    symbols (guardSystem a b cs gs es) = 13 * cs.flatten.length + 3 * cs.length +
      32 * gs.length + guardSymbols gs + symbols es := by
  have h := Switch.cnf_count (X := X) a b cs
  have k := Switch.rows_count a b gs
  have eq : symbols (Switch.plain (B := B) es) = symbols es := by
    simp [symbols,Switch.plain,Switch.lift,Function.comp_def]
  simp only [guardSystem,List.length_append,symbols_append,eq]
  have len : (Switch.plain (B := B) es).length = es.length := List.length_map _
  omega

end JCA.Words
