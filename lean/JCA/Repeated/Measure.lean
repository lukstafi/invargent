import JCA.Repeated.Mass

namespace JCA.Repeated.Universal
open History Binary Stacks Interpreter Size

def symbolsOf (x : Instance) : Tape :=
  Interpreter.tape x.1 ++ ticks x.2.left ++ ticks x.2.right ++ ticks x.2.state

def empty : Instance := ([],⟨0,0,0⟩)

def length (x : Instance) := (symbolsOf x).length

theorem ticks_length (n : Nat) : (ticks n).length = n := by
  induction n <;> simp_all [ticks]

theorem unary_length (x : Instance) : length x = (x.1.map (fun i => dest i + 2)).sum +
    x.2.left + x.2.right + x.2.state := by
  have len (M : CM2.Code) : (Interpreter.tape M).length = (M.map fun i => dest i + 2).sum := by
    induction M with
    | nil => rfl
    | cons i tail ih =>
      unfold Interpreter.tape at *
      rw [List.flatMap_cons,List.length_append,ih]
      simp only [word,List.length_cons,List.length_append,List.length_nil,ticks_length,
        List.map_cons,List.sum_cons]
  simp [length,symbolsOf,ticks_length,len,Nat.add_assoc]

abbrev View := Letter PC Symbol

section
variable {A U Q B : Type} [DecidableEq Q] [DecidableEq B] [DecidableEq A] [DecidableEq U]
  (ls : Cover (Label A (Letter Q B) U)) (rs : Table (Label A (Letter Q B) U))

def price (z : B) := charge ls rs + mass ls rs (.atom (.sym z))
def bill (t : List B) := (t.map (price ls rs)).sum

private theorem plus (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs <;> simp_all [Nat.add_assoc]

private theorem rev (xs : List Nat) : xs.reverse.sum = xs.sum := by
  induction xs <;> simp_all [plus,Nat.add_comm]

theorem on_tape (s : List B) :
    mass ls rs (Stacks.tape s) = mass ls rs (.atom .last) + bill ls rs s := by
  have cost (t : List B) : mass ls rs (Stacks.pack t (.atom .last)) =
      mass ls rs (.atom .last) + bill ls rs t := by
    induction t with
    | nil => simp [bill,Stacks.pack]
    | cons a t ih =>
      change mass ls rs (.pair (.atom (.sym a)) (Stacks.pack t (.atom .last))) = _
      rw [mass_pair,ih]
      simp only [bill,List.map_cons,List.sum_cons,price]
      omega
  rw [Stacks.tape,cost]
  simp [bill,rev]

theorem bounds (symbols : Cover B) (t : List B) :
    t.length ≤ bill ls rs t ∧ bill ls rs t ≤ t.length * bill ls rs symbols.items := by
  induction t with
  | nil => simp [bill]
  | cons a tail ih =>
    have pos : 0 < price ls rs a :=
      Nat.lt_of_lt_of_le (Size.positive _ _ _) (Nat.le_add_right _ _)
    have upper : price ls rs a ≤ bill ls rs symbols.items :=
      in_sum (List.mem_map.mpr ⟨a,symbols.complete a,rfl⟩)
    rw [List.length_cons,Nat.succ_mul]
    change _ ≤ price ls rs a + bill ls rs tail ∧ price ls rs a + bill ls rs tail ≤ _
    omega

end

variable {A U : Type} [DecidableEq A] [DecidableEq U]
  (ls : Cover (Label A View U)) (rs : Table (Label A View U))

theorem on_input (x : Instance) :
    mass ls rs (start x) = mass ls rs (start empty) + bill ls rs (symbolsOf x) := by
  have zero : bill ls rs [] = 0 := rfl
  have append (x y) : bill ls rs (x ++ y) = bill ls rs x + bill ls rs y := by simp [bill,plus]
  simp only [start,visible,Interpreter.input,node,mass_pair,on_tape,empty,ticks,symbolsOf,
    show Interpreter.tape [] = [] from rfl,append,zero]
  omega

end JCA.Repeated.Universal
