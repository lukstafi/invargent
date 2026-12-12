import JCA.PairWords.Labels

namespace JCA.PairWords
open Words Pattern
open Groups (Port Ports ports each)
variable {S : Type} {rank : S → Nat} {n : Nat}

inductive Wire (n : Nat) where
  | z (i : Fin n)
  | h (i : Fin n) (j : Port i)
  | y (i : Fin n) (j : Port i)
  | rest (i : Fin n)

open Wire
abbrev Clause (rank : S → Nat) (n : Nat) := Constraint rank (Wire n)

def wires (n : Nat) : List (Wire n) :=
  (LowerRun.indices n).map z ++ ports h ++ ports y ++ (LowerRun.indices n).map rest

theorem listed (x : Wire n) : x ∈ wires n := by
  have all (f : Ports n (Wire n)) (i j) : f i j ∈ ports f :=
    (each f (fun a => a ∈ ports f)).mp (fun _ m => m) i j
  cases x with
  | h i j => exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ (all _ i j)))
  | y i j => exact List.mem_append_left _ (List.mem_append_right _ (all _ i j))
  | _ => simp [wires,LowerRun.covered]

variable (s : Signature rank) (b : Letter rank)

def meet (rank : S → Nat) (n : Nat) : Clause rank n :=
  ports fun i j => ⟨hole (y i j),hole (z i)⟩

def pins (n : Nat) : Clause rank n :=
  ports fun i j => ⟨hole (h i j),lift (low s b i)⟩

def pre (sample : Clause rank n) : Bool → Clause rank n
  | false => meet rank n
  | true => sample

def post (n : Nat) : Bool → Clause rank n
  | false => pins s b n
  | true => []

variable (g : Wire n → Tree rank)

theorem meet_iff : Holds (meet rank n) g ↔ ∀ i j, g (y i j) = g (z i) := by
  rw [Holds,meet,each]; rfl

theorem pins_iff : Holds (pins s b n) g ↔ ∀ i j, g (h i j) = low s b i := by
  rw [Holds,pins,each]; simp only [eval_lift,Pattern.eval]

/-- At the example each marker must change root. Within a group
    different markers must receive different values. -/
structure High : Prop where
  up : ∀ i j, ∃ v, g (h i j) = next s.g v
  distinct : ∀ i j k, g (h i j) = g (h i k) → j = k

structure Read (w : Fin n → Word rank) : Prop where
  usePort : ∀ i j, g (y i j) = applyWord (w i) (low s b i) ∨
    ∃ k, g (y i j) = applyWord (w i) (g (h i k))

end JCA.PairWords
