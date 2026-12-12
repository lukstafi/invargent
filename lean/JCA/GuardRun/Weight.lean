import JCA.GuardRun.Cost

namespace JCA.GuardRun
open Words Normalize Switch GuardVar
variable {A X B : Type}

/-- Comparing two names inspects the tag and, for a slack or remainder,
    a clause or both sides of its guard. -/
def weight : GuardVar A X B → Nat
  | .slack c => c.length + 1
  | .common g | .rest g _ => g.lhs.length + g.rhs.length + 1
  | _ => 1

theorem positive (x : GuardVar A X B) : 0 < weight x := by
  cases x <;> exact Nat.succ_pos _

def mass (xs : List (GuardVar A X B)) := (xs.map weight).sum

@[simp] theorem mass_cons (x : GuardVar A X B) (xs : List (GuardVar A X B)) :
    mass (x::xs) = weight x + mass xs := rfl

@[simp] theorem mass_nil : mass ([] : List (GuardVar A X B)) = 0 := rfl

@[simp] theorem mass_append (xs ys : List (GuardVar A X B)) :
    mass (xs ++ ys) = mass xs + mass ys := by
  induction xs <;> simp_all [Nat.add_assoc]

theorem mass_length (xs : List (GuardVar A X B)) : xs.length ≤ mass xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have h := positive x
    rw [List.length_cons,mass_cons]
    omega

def vars (e : Expr A X) : List X := e.filterMap Sum.getRight?

@[simp] theorem pool_cons (l r : Expr A X) (es : System A X) :
    pool ((l,r)::es) = vars l ++ (vars r ++ pool es) := by
  simp [pool,vars,List.append_assoc]

@[simp] theorem pool_append (es fs : System A X) :
    pool (es ++ fs) = pool es ++ pool fs := by simp [pool]

theorem lift_mass (e : Expr A X) : mass (vars (lift (B := B) e)) ≤ e.length := by
  induction e with
  | nil => exact Nat.zero_le _
  | cons x e ih =>
    cases x with
    | inl => exact Nat.le.step ih
    | inr =>
      change 1 + mass (vars (lift (B := B) e)) ≤ e.length + 1
      omega

theorem plain_mass (es : System A X) :
    mass (pool (plain (B := B) es)) ≤ symbols es := by
  induction es with
  | nil => exact Nat.zero_le _
  | cons p es ih =>
    change mass (pool ((lift p.1,lift p.2)::plain (B := B) es)) ≤
      p.1.length + p.2.length + symbols es
    rw [pool_cons,mass_append,mass_append,← Nat.add_assoc]
    exact Nat.add_le_add (Nat.add_le_add (lift_mass _) (lift_mass _)) ih

variable (a b : A)

theorem checks_mass (c : List (B × Bool)) :
    mass (pool (c.flatMap (check (X := X) a b))) = 6*c.length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have val : mass (pool (check (X := X) a b l)) = 6 := rfl
    rw [List.flatMap_cons,pool_append,mass_append,val,ih,List.length_cons]
    omega

theorem bits_mass (c : List (B × Bool)) :
    mass (vars (A := A) (c.map fun l => .inr (bit (A := A) (X := X) l))) = c.length := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change 1 + mass (vars (A := A) (c.map fun l => .inr (bit (A := A) (X := X) l))) = c.length+1
    omega


theorem clause_mass (c : List (B × Bool)) :
    mass (pool (clause (X := X) a b c)) = 8*c.length + 1 := by
  rw [clause,pool_append,mass_append,checks_mass,pool_cons,mass_append,bits_mass]
  change 6*c.length + (c.length + (c.length + 1 + 0)) = _
  omega

theorem clauses_mass (cs : CNF B) :
    mass (pool (cs.flatMap (clause (X := X) a b))) = 8*cs.flatten.length + cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,pool_append,mass_append,clause_mass,ih,
      List.flatten_cons,List.length_append,List.length_cons]
    omega

theorem part_mass (g : Guard A X B) (side : Bool) (e : Expr A X) :
    mass (pool (part g side e)) ≤
      e.length + 6*(g.lhs.length + g.rhs.length + 1) + 4 := by
  have h := lift_mass (B := B) e
  simp only [part,pool_cons,mass_append]
  generalize mass (vars (lift (B := B) e)) = v at h ⊢
  simp [vars,pool,weight,Sum.getRight?]
  omega

theorem row_mass (g : Guard A X B) :
    mass (pool (row a b g)) ≤ 26 + 13*(g.lhs.length + g.rhs.length) := by
  have val : mass (pool (check (X := X) a b g.cond)) = 6 := rfl
  simp only [row,pool_append,mass_append,val]
  have l := part_mass g false g.lhs
  have r := part_mass g true g.rhs
  omega

theorem rows_mass (gs : List (Guard A X B)) :
    mass (pool (gs.flatMap (row a b))) ≤ 26*gs.length + 13*guardSymbols gs := by
  induction gs with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have h := row_mass a b g
    rw [List.flatMap_cons,pool_append,mass_append,List.length_cons]
    simp only [guardSymbols,List.map_cons,List.sum_cons] at ih ⊢
    omega

/-- A clause payload occurs once. Each guard payload occurs twelve
    times. Even structural comparisons can therefore scan the whole
    generated name pool in linear work. -/
theorem pool_mass (cs : CNF B) (gs : List (Guard A X B)) (es : System A X) :
    mass (pool (guardSystem a b cs gs es)) ≤ 26 * width cs gs es := by
  have cnf := clauses_mass (X := X) a b cs
  have links := rows_mass a b gs
  have sys := plain_mass (B := B) es
  simp only [guardSystem,pool_append,mass_append,width]
  omega

end JCA.GuardRun
