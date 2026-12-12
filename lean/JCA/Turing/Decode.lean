import JCA.Turing.Program

namespace JCA.Turing.Diagonal

/-- Read complete unary fields. The final check in decode rejects
    incomplete fields and any other noncanonical representation. -/
def readFields : List Bool → Nat → List Nat
  | [], _ => []
  | false::bs, n => n :: readFields bs 0
  | true::bs, n => readFields bs (n+1)

theorem unary (n k : Nat) (bs : List Bool) :
    readFields (List.replicate n true ++ false::bs) k = (k+n) :: readFields bs 0 := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,readFields,ih,show k+1+n=k+(n+1) by omega]

theorem fields_ok (p : Program) : readFields p.encode 0 = p.fields := by
  unfold Program.encode
  induction p.fields with
  | nil => rfl
  | cons n l ih =>
    simp only [List.flatMap_cons,List.append_assoc,List.singleton_append,unary,Nat.zero_add,ih]

def parseDir : Nat → Dir
  | 0 => .left
  | 1 => .stay
  | _ => .right

def parse (s e : Nat) : Nat → Instr s e
  | 0 => none
  | n+1 =>
    let q := (n/3)/(e+3) % (s+1)
    let a := (n/3) % (e+3)
    some (⟨q,Nat.mod_lt _ (by omega)⟩,⟨a,Nat.mod_lt _ (by omega)⟩,parseDir (n%3))

theorem parse_entry {s e : Nat} (i : Instr s e) : parse s e (entry i) = i := by
  rcases i with _|⟨q,a,d⟩
  · rfl
  have small : dir d < 3 := by cases d <;> decide
  have back : parseDir (dir d) = d := by cases d <;> rfl
  simp [entry,parse,Nat.mul_add_div (m := 3) (by decide),Nat.mul_add_mod,
    Nat.mod_eq_of_lt small,Nat.div_eq_of_lt small,Nat.mul_add_div (m := e+3) (by omega),
    Nat.mod_eq_of_lt a.isLt,Nat.div_eq_of_lt a.isLt,Nat.mod_eq_of_lt q.isLt,back]

/-- Row-major lookup, including the offset caused by preceding rows. -/
theorem lookup {n m : Nat} (row : Fin n → Fin m → Nat) (q : Fin n) (a : Fin m) :
    (List.ofFn fun i => List.ofFn (row i)).flatten[q.val*m + a.val]? = some (row q a) := by
  induction n with
  | zero => exact Fin.elim0 q
  | succ n ih =>
    rw [List.ofFn_succ,List.flatten_cons]
    cases q using Fin.cases with
    | zero =>
      simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
      rw [List.getElem?_append_left (by simp),List.getElem?_ofFn,dif_pos a.isLt]
    | succ q =>
      rw [Fin.val_succ,Nat.succ_mul,List.getElem?_append_right (by simp; omega),
        List.length_ofFn,show q.val*m + m + a.val - m = q.val*m + a.val by omega]
      exact ih (fun i => row i.succ) q

def ofFields : List Nat → Option Program
  | s::e::i::table => some {
      states := s
      extra := e
      initial := ⟨i % (s+1),Nat.mod_lt _ (by omega)⟩
      next q a := parse s e (table[q.val*(e+3)+a.val]?.getD 0) }
  | _ => none

theorem ofFields_ok (p : Program) : ofFields p.fields = some p := by
  obtain ⟨s,e,i,t⟩ := p
  have back : (fun (q : Q s) (a : A e) => parse s e
      ((List.ofFn fun q => List.ofFn fun a => entry (t q a)).flatten[q.val*(e+3)+a.val]?.getD 0))
      = t := by
    funext q a
    rw [lookup (fun i j => entry (t i j)) q a]
    exact parse_entry _
  simp only [Program.fields,ofFields,Nat.mod_eq_of_lt i.isLt,back]

def decode (bits : List Bool) : Option Program :=
  match ofFields (readFields bits 0) with
  | none => none
  | some p => if p.encode = bits then some p else none

theorem decode_encode (p : Program) : decode p.encode = some p := by
  simp [decode,fields_ok,ofFields_ok]

theorem encode_injective {p q : Program} (h : p.encode = q.encode) : p = q := by
  have := congrArg decode h
  rw [decode_encode,decode_encode] at this
  exact Option.some.inj this

theorem decode_iff (bits : List Bool) (p : Program) :
    decode bits = some p ↔ p.encode = bits := by
  constructor
  · unfold decode
    split
    · intro h; contradiction
    · split
      · next e => intro h; cases h; exact e
      · intro h; contradiction
  · rintro rfl
    exact decode_encode _

end JCA.Turing.Diagonal
