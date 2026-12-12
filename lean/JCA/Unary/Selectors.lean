import JCA.Unary.Selection
import JCA.Unary.Numbering

namespace JCA.Unary.Guarded
open CNF Words.ThreeSAT
variable {A X B : Type}

/-- Boolean selectors and clause suffixes use their own wires.
    The arithmetic part reuses the adder construction. -/
inductive Node (A X B : Type) where
  | arith (w : Wire A X)
  | flag (x : B)
  | suffix (c : List (B × Bool))
  deriving DecidableEq

def flags (u : Node A X B → Bool) (x : B) := u (.flag x)
def values (u : Node A X B → Bool) (w : Wire A X) := u (.arith w)

def satisfied (v : B → Bool) : List (B × Bool) → Bool
  | [] => false
  | l :: t => (v l.1 == l.2) || satisfied v t

theorem satisfied_iff (v : B → Bool) (c : List (B × Bool)) :
    satisfied v c ↔ ∃ l ∈ c, v l.1 = l.2 := by
  induction c with
  | nil => simp [satisfied]
  | cons l t ih => simp only [satisfied,Bool.or_eq_true,beq_iff_eq,ih,List.mem_cons,or_and_right,exists_or,exists_eq_left]

def extend (v : B → Bool) (l : X → Nat) : Node A X B → Bool
  | .arith w => model l w
  | .flag x => v x
  | .suffix c => satisfied v c

def steps : List (B × Bool) → Formula (Node A X B)
  | [] => pin (.suffix []) false
  | l :: t => gate (fun a b => (a == l.2) || b) (.flag l.1) (.suffix t) (.suffix (l :: t)) ++
      steps t

def requireClause (c : List (B × Bool)) : Formula (Node A X B) :=
  steps c ++ pin (.suffix c) true

theorem steps_sound {u : Node A X B → Bool} {c : List (B × Bool)} (h : Models u (steps c)) :
    u (.suffix c) = satisfied (flags u) c := by
  induction c with
  | nil => exact (pinned ..).mp h
  | cons l t ih =>
    rw [steps,combined,output] at h
    rw [h.1,ih h.2]
    rfl

theorem steps_complete (v : B → Bool) (l : X → Nat) (c : List (B × Bool)) :
    Models (extend (A := A) v l) (steps c) := by
  induction c with
  | nil => exact (pinned ..).mpr rfl
  | cons b t ih =>
    rw [steps,combined,output]
    exact ⟨rfl,ih⟩

theorem each {I V : Type} (u : V → Bool) (parts : I → Formula V) (is : List I) :
    Models u (is.flatMap parts) ↔ ∀ i ∈ is, Models u (parts i) := by
  induction is with
  | nil => simp
  | cons i is ih => rw [List.flatMap_cons,combined,ih,List.forall_mem_cons]

theorem clauses_sound {u : Node A X B → Bool} {cs : Words.CNF B}
    (h : Models u (cs.flatMap requireClause)) : Words.Allowed (flags u) cs := by
  intro c m
  have ok := (each ..).mp h c m
  rw [requireClause,combined,pinned] at ok
  exact (satisfied_iff ..).mp ((steps_sound ok.1).symm.trans ok.2)

theorem clauses_complete {cs : Words.CNF B} {v : B → Bool} (l : X → Nat)
    (ok : Words.Allowed v cs) : Models (extend (A := A) v l) (cs.flatMap requireClause) := by
  apply (each ..).mpr
  intro c m
  rw [requireClause,combined,pinned]
  exact ⟨steps_complete v l c,(satisfied_iff ..).mpr (ok c m)⟩

theorem steps_size (c : List (B × Bool)) :
    (steps (A := A) (X := X) c).length = 4 * c.length + 1 := by
  induction c with
  | nil => rfl
  | cons b t ih =>
    rw [steps,List.length_append,ih,List.length_cons,Nat.mul_succ]
    change 4 + _ = _
    omega

theorem clause_size (cs : Words.CNF B) :
    (cs.flatMap (requireClause (A := A) (X := X))).length =
      4 * cs.flatten.length + 2 * cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,requireClause,List.length_append,
      steps_size,ih,List.flatten_cons,List.length_append,List.length_cons,Nat.mul_add,
      Nat.mul_succ]
    simp only [pin,List.length_cons,List.length_nil]
    omega

end JCA.Unary.Guarded
