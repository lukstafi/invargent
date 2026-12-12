import JCA.Arithmetic.Rows

/- A self-delimiting binary encoding of the sparse inequalities. Encode
   m in unary. Each row and each term begins with a 1. A 0 ends each
   list. The magnitude, sign and variable of each term have fixed widths. -/
namespace JCA.Arithmetic.Encoding

variable {m : Nat}

def bits : Nat → Nat → List Bool → List Bool
  | 0, _, rest => rest
  | k+1, n, rest => decide (n % 2 = 1) :: bits k (n/2) rest

theorem bits_length (k n : Nat) (rest : List Bool) :
    (bits k n rest).length = k + rest.length := by
  induction k generalizing n with
  | zero => simp [bits]
  | succ k ih => simp [bits,ih]; omega

theorem bits_unique {k x y : Nat} {u v : List Bool}
    (lx : x < 2^k) (ly : y < 2^k) (same : bits k x u = bits k y v) :
    x = y ∧ u = v := by
  induction k generalizing x y with
  | zero =>
    rw [Nat.pow_zero] at lx ly
    exact ⟨by omega,same⟩
  | succ k ih =>
    rw [Nat.pow_succ] at lx ly
    simp only [bits,List.cons.injEq,decide_eq_decide] at same
    have ⟨half,tail⟩ := ih (x := x/2) (y := y/2) (by omega) (by omega) same.2
    exact ⟨by omega,tail⟩

def index : Var m → Nat
  | .den => 0
  | .z => 1
  | .x => 2
  | .priv i => i.val + 3

theorem index_bound (v : Var m) : index v < 2^(m+2) := by
  have width (n : Nat) : n+3 ≤ 2^(n+2) := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      omega
  have := width m
  cases v <;> simp only [index] <;> omega

theorem index_unique {p q : Var m} (same : index p = index q) : p = q := by
  cases p <;> cases q <;> simp [index] at same ⊢ <;> first | omega | exact Fin.ext same

def form : Form m → List Bool → List Bool
  | [], rest => false::rest
  | (a,v)::xs, rest => true :: decide (a < 0) ::
      bits (m+m+1) a.natAbs (bits (m+2) (index v) (form xs rest))

theorem form_length (q : Form m) (u : List Bool) :
    (form q u).length = (3*m+5)*q.length + 1 + u.length := by
  induction q with
  | nil => simp [form]; omega
  | cons t q ih =>
    cases t
    simp only [form,List.length_cons,bits_length,ih,Nat.mul_succ]
    omega

theorem form_unique {q r : Form m} {u v : List Bool} (l : Fits q) (h : Fits r)
    (same : form q u = form r v) : q = r ∧ u = v := by
  induction q generalizing r with
  | nil =>
    cases r with
    | nil => exact ⟨rfl,(List.cons.inj same).2⟩
    | cons t => cases t; cases (List.cons.inj same).1
  | cons t q ih =>
    obtain ⟨a,i⟩ := t
    cases r with
    | nil => cases (List.cons.inj same).1
    | cons t r =>
      obtain ⟨b,j⟩ := t
      rw [fits_cons] at l h
      simp only [form,List.cons.injEq, true_and, decide_eq_decide] at same
      have pos := Nat.two_pow_pos (m+m)
      obtain ⟨magnitude,tail⟩ := bits_unique (by rw [Nat.pow_succ]; omega)
        (by rw [Nat.pow_succ]; omega) same.2
      obtain ⟨idx,rest⟩ := bits_unique (index_bound i) (index_bound j) tail
      have coeff : a = b := by omega
      obtain ⟨rfl,rfl⟩ := ih l.2 h.2 rest
      rw [coeff, index_unique idx]
      exact ⟨rfl,rfl⟩

def body : Rows m → List Bool
  | [] => [false]
  | q::qs => true :: form q (body qs)

theorem body_length (qs : Rows m) :
    (body qs).length = (3*m+5)*terms qs + 2*qs.length + 1 := by
  induction qs with
  | nil => simp [body,terms]
  | cons t qs ih =>
    simp only [body,List.length_cons,form_length,terms,ih,Nat.mul_add]
    omega

theorem body_unique {qs rs : Rows m} (l : ∀ q ∈ qs, Fits q) (h : ∀ r ∈ rs, Fits r)
    (same : body qs = body rs) : qs = rs := by
  induction qs generalizing rs with
  | nil => cases rs <;> simp_all [body]
  | cons q qs ih =>
    cases rs with
    | nil => cases (List.cons.inj same).1
    | cons r rs =>
      rw [List.forall_mem_cons] at l h
      obtain ⟨rfl,tail⟩ := form_unique l.1 h.1 (List.cons.inj same).2
      rw [ih l.2 h.2 tail]

def header : Nat → List Bool → List Bool
  | 0, u => false :: u
  | n+1, u => true :: header n u

theorem header_length (m : Nat) (u : List Bool) : (header m u).length = m+1+u.length := by
  induction m <;> simp_all [header] <;> omega

theorem header_unique {n : Nat} {u v : List Bool} (same : header m u = header n v) :
    m = n ∧ u = v := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact ⟨rfl,(List.cons.inj same).2⟩
    | succ => cases (List.cons.inj same).1
  | succ m ih =>
    cases n with
    | zero => cases (List.cons.inj same).1
    | succ n =>
      have h := ih (List.cons.inj same).2
      exact ⟨congrArg Nat.succ h.1,h.2⟩

def encode (m : Nat) (rs : Rows m) := header m (body rs)

theorem unique {n : Nat} {qs : Rows m} {rs : Rows n}
    (l : ∀ q ∈ qs, Fits q) (h : ∀ r ∈ rs, Fits r) (same : encode m qs = encode n rs) :
    (⟨m,qs⟩ : (k : Nat) × Rows k) = ⟨n,rs⟩ := by
  obtain ⟨rfl,e⟩ := header_unique same
  rw [body_unique l h e]

/-- All coefficients, variables, row delimiters and m itself are encoded. -/
theorem quadratic_size (m : Nat) : (encode m (rows m)).length =
    m + 1 + ((3*m+5)*(12*m+7) + 2*(2*m+3) + 1) := by
  rw [encode,header_length,body_length,(rows_size m).1,(rows_size m).2]

end JCA.Arithmetic.Encoding
