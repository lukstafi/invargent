import JCA.Repeated.CM2

/- A concrete surjection from natural numbers to instruction lists.
   Write an instruction number as a run of ones followed by a zero.
   Use the leading binary one as an end marker for the whole program. -/
namespace JCA.Repeated.CM2

def number : Op → Nat
  | .incL => 0
  | .incR => 1
  | .decL p => 2*p+2
  | .decR p => 2*p+3

def parse : Nat → Op
  | 0 => .incL
  | 1 => .incR
  | k+2 => if k % 2 = 0 then .decL (k/2) else .decR (k/2)

theorem parse_number (i : Op) : parse (number i) = i := by
  cases i with
  | incL | incR => rfl
  | decL p =>
    rw [number,parse,if_pos (by omega)]
    congr; omega
  | decR p =>
    rw [number,show 2*p+3=2*p+1+2 by omega,parse,if_neg (by omega)]
    congr; omega

def stream (M : Code) := M.flatMap (fun i => List.replicate (number i) true ++ [false])

def scan (n : Nat) : List Bool → Code
  | [] => []
  | true :: tail => scan (n+1) tail
  | false :: tail => parse n :: scan 0 tail

theorem scan_bits (n m : Nat) (tail : List Bool) :
    scan n (List.replicate m true ++ false :: tail) = parse (n+m) :: scan 0 tail := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,List.cons_append,scan,ih,show n+1+m=n+(m+1) by omega]

theorem scan_stream (M : Code) : scan 0 (stream M) = M := by
  induction M with
  | nil => rfl
  | cons i tail ih =>
    change scan 0 ((List.replicate (number i) true ++ [false]) ++ stream tail) = _
    rw [List.append_assoc,List.singleton_append,scan_bits,Nat.zero_add,parse_number,ih]

def pack : List Bool → Nat
  | [] => 1
  | b :: bs => 2 * pack bs + (if b then 1 else 0)

theorem pack_pos (bs : List Bool) : 0 < pack bs := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih => rw [pack]; omega

def bits (n : Nat) : List Bool :=
  if h : n < 2 then [] else decide (n % 2 = 1) :: bits (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem bits_pack (bs : List Bool) : bits (pack bs) = bs := by
  induction bs with
  | nil => rw [pack,bits]; rfl
  | cons b bs ih =>
    have pos := pack_pos bs
    have half : pack (b :: bs) / 2 = pack bs := by rw [pack]; split <;> omega
    have bit : decide (pack (b :: bs) % 2 = 1) = b := by cases b <;> simp [pack] <;> omega
    rw [bits,dif_neg (by rw [pack]; omega),half,bit,ih]

def serial (M : Code) := pack (stream M)
def decode (n : Nat) := scan 0 (bits n)

theorem roundtrip (M : Code) : decode (serial M) = M := by
  rw [serial,decode,bits_pack,scan_stream]

end JCA.Repeated.CM2
