import JCA.SampleDAG.Degree

namespace JCA.SampleDAG
open Polynomial LinearExamples
open DAG (Mask Problem universal)

variable {S X : Type} {rank : S → Nat} {n m k w r : Nat}

/-- Reserve one slot per parameter and coordinate. Each gate needs a
    tag, a name or symbol, and a pointer for each constructor argument. -/
def gateSlots : DAG.Cell rank m k → Nat
  | .input _ => 2
  | .node g _ => 2 + rank g

def slots (B : Scheme rank n m k) := m + n + (B.nodes.toList.map gateSlots).sum

theorem slots_le (arity : ∀ g, rank g ≤ r) (B : Scheme rank n m k) :
    slots B ≤ m + n + k * (2+r) := by
  apply Nat.add_le_add_left
  suffices ∀ cells : List (DAG.Cell rank m k),
      (cells.map gateSlots).sum ≤ cells.length * (2+r) by
    simpa using this B.nodes.toList
  intro cells
  induction cells with
  | nil => simp
  | cons a cells ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ (2+r)]
    refine Nat.add_le_add ?_ ih
    cases a with
    | input => exact Nat.le_add_right _ _
    | node g _ => exact Nat.add_le_add_left (arity g) _

def room (l : Nat) := l + l + cap l * (2+l)

theorem room_degree (l : Nat) : room l ≤ room 1 * (l+1)^10 :=
  (plus (plus linear linear)
    (times (show Growth cap from ⟨9,cap_degree⟩) (plus (constant 2) linear))).le l

variable [DecidableEq S]

theorem accepted_size (arity : ∀ g, rank g ≤ r) {u : Mask n} {Q : Problem rank n w}
    {rows : List (Sample rank n)} {B : Scheme rank n m k}
    (ok : (execute arity u Q rows B).1) :
    let l := size Q rows r
    k ≤ cap 1 * (l+1)^9 ∧ slots B ≤ room 1 * (l+1)^10 := by
  rw [(execute_ok ..).1,verify_iff] at ok
  let l := size Q rows r
  have le : k ≤ cap l := by
    apply Nat.le_trans ok.2.1
    unfold cap l size
    apply bound_mono <;> omega
  refine ⟨Nat.le_trans le (cap_degree l),
    Nat.le_trans (slots_le arity B) (Nat.le_trans ?_ (room_degree l))⟩
  unfold room
  apply Nat.add_le_add
  · unfold l size
    omega
  · exact Nat.mul_le_mul le (Nat.add_le_add_left (by unfold l size; omega) _)

theorem all_work (arity : ∀ g, rank g ≤ r) (u : Mask n) (Q : Problem rank n w)
    (rows : List (Sample rank n)) (B : Scheme rank n m k) :
    (execute arity u Q rows B).2 ≤ polynomial 1 * (size Q rows r + 1)^73 :=
  Nat.le_trans (execute_ok ..).2 (work_degree _)

/-- The typed verifier, uniform over all candidate dimensions.
    Only the completeness direction needs independent example blanks. -/
theorem polynomial_verifier [DecidableEq X] (A : Alphabet rank)
    (arity : ∀ g, rank g ≤ r) (u : Mask n)
    {Q : Problem rank n w} {D C : Constraint rank (Fin n)}
    {es : Samples rank (Fin n) X} (rep : Q.Represents D C)
    (nd : Independent (Certificate.names n) es) :
    let rows := es.map encode
    let l := size Q rows r
    (∀ m k (B : Scheme rank n m k),
      (execute arity u Q rows B).2 ≤ polynomial 1 * (l+1)^73) ∧
    (Prefix (universal u) D C es ↔ ∃ m k, ∃ B : Scheme rank n m k,
      slots B ≤ room 1 * (l+1)^10 ∧ (execute arity u Q rows B).1) := by
  intro rows l
  refine ⟨fun _ _ _ => all_work ..,?_⟩
  rw [certificate A arity u rep nd,admits_iff arity]
  constructor
  · rintro ⟨m,k,B,ok⟩
    exact ⟨m,k,B,(accepted_size arity ok).2,ok⟩
  · rintro ⟨m,k,B,_,ok⟩
    exact ⟨m,k,B,ok⟩

end JCA.SampleDAG
