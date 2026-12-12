import JCA.Groups.Ends
import JCA.Tandem.Gates

namespace JCA.Groups
open Words Pattern
variable {S X H : Type} {rank : S → Nat} {n : Nat}

inductive Wire (n : Nat) where
  | z (i : Fin n)
  | h (i : Fin n) (j : Port i)
  | y (i : Fin n) (j : Port i)

open Wire

abbrev Clause (rank : S → Nat) (n : Nat) := Constraint rank (Wire n)

def ports (f : Ports n X) := (LowerRun.indices n).flatMap (fun i =>
  (LowerRun.indices (width i+1)).map (f i))

theorem each (f : Ports n X) (P : X → Prop) :
    (∀ x ∈ ports f, P x) ↔ ∀ i j, P (f i j) := by
  simp only [ports,List.forall_mem_flatMap,List.forall_mem_map,LowerRun.covered,forall_const]

def wires (n : Nat) := (LowerRun.indices n).map z ++ ports h ++ ports y

theorem listed (x : Wire n) : x ∈ wires n := by
  have all (f : Ports n (Wire n)) (i j) : f i j ∈ ports f :=
    (each f (fun a => a ∈ ports f)).mp (fun _ m => m) i j
  cases x with
  | z i => exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨i,LowerRun.covered _,rfl⟩))
  | h i j => exact List.mem_append_left _ (List.mem_append_right _ (all _ i j))
  | y i j => exact List.mem_append_right _ (all _ i j)

variable (s : Signature rank) (b : Letter rank)

def meet (rank : S → Nat) (n : Nat) : Clause rank n :=
  ports fun i j => ⟨hole (y i j),hole (z i)⟩

def pins (n : Nat) : Clause rank n :=
  ports fun i j => ⟨hole (h i j),lift s.base⟩

def grouped (n : Nat) : Clause rank n :=
  ports fun i j => ⟨hole (h i j),lift (signal s i)⟩

def agree (rank : S → Nat) (n : Nat) : Clause rank n :=
  ports fun i j => ⟨hole (y i j),hole (y i 0)⟩

def tags (n : Nat) : Clause rank n :=
  (LowerRun.indices n).flatMap fun i =>
    (LowerRun.indices (width i)).map fun j =>
      ⟨hole (h i j.succ),lift (applyWord (label s b i j.succ.val) s.base)⟩

def pre (sample : Clause rank n) : Option Bool → Clause rank n
  | none => meet rank n
  | some false => grouped s n
  | some true => tags s b n ++ sample

def post (low : Clause rank n) : Option Bool → Clause rank n
  | none => pins s n ++ low
  | some false => agree rank n
  | some true => []

variable (g : Wire n → Tree rank)

theorem meet_iff : Holds (meet rank n) g ↔ ∀ i j, g (y i j) = g (z i) := by
  rw [Holds,meet,each]; rfl

theorem pins_iff : Holds (pins s n) g ↔ ∀ i j, g (h i j) = s.base := by
  rw [Holds,pins,each]; simp only [eval_lift,Pattern.eval]

theorem grouped_iff : Holds (grouped s n) g ↔ ∀ i j, g (h i j) = signal s i := by
  rw [Holds,grouped,each]; simp only [eval_lift,Pattern.eval]

theorem agree_iff : Holds (agree rank n) g ↔ ∀ i j, g (y i j) = g (y i 0) := by
  rw [Holds,agree,each]; rfl

theorem tags_iff : Holds (tags s b n) g ↔
    ∀ i (j : Fin (width i)), g (h i j.succ) = applyWord (label s b i j.succ.val) s.base := by
  simp only [Holds,tags,List.forall_mem_flatMap,List.forall_mem_map,LowerRun.covered,
    forall_const,Pattern.eval,eval_lift]

theorem both (u v : Clause rank n) :
    Holds (u ++ v) g ↔ Holds u g ∧ Holds v g := List.forall_mem_append

end JCA.Groups
