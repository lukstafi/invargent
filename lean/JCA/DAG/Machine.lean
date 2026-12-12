import JCA.DAG.Budget
import JCA.DAG.Input

namespace JCA.DAG
open Certificate

/-- An oversized witness fails after inspecting at most cap + 1 cells. -/
def fits : Nat → Bits → Bool
  | _, [] => true
  | 0, _::_ => false
  | k+1, _::xs => fits k xs

theorem fits_iff (k : Nat) (s : Bits) : fits k s ↔ s.length ≤ k := by
  induction s generalizing k with
  | nil => simp [fits]
  | cons b s ih => cases k <;> simp [fits,ih]

def Codec.exactly {α : Type} (A : Codec α) (s : Bits) : Option α :=
  match A.read s with
  | some (v,[]) => some v
  | _ => none

theorem Codec.exactly_iff {α : Type} (A : Codec α) (s : Bits) (v : α) :
    A.exactly s = some v ↔ s = A.pack v := by
  constructor
  · unfold exactly
    split
    · rename_i a e
      intro eq
      cases eq
      simpa using (A.spec ..).mp e
    · simp
  · rintro rfl
    simp [exactly,(A.spec _ v []).mpr (List.append_nil _).symm]

variable {q n m r : Nat} {rank : Fin q → Nat}

def Instance.cap (I : Instance rank) (r : Nat) := certificateBound I.n I.m r

/-- Read the question and certificate from independent bitstrings.
    Both streams must end at a field boundary with no trailing data. -/
def machine (rank : Fin q → Nat) (r : Nat) (source witness : Bits) : Bool :=
  match (instanceCodec rank).exactly source with
  | some I =>
    fits (maxBits q I.n (I.cap r) r) witness && bitCheck I.u I.P (I.cap r) witness
  | none => false

def meter (arity : ∀ g, rank g ≤ r) (source witness : Bits) : Bool × Nat :=
  match (instanceCodec rank).exactly source with
  | some I =>
    if fits (maxBits q I.n (I.cap r) r) witness then
      measured arity I.u I.P (I.cap r) witness
    else (false,0)
  | none => (false,0)

theorem machine_pack (arity : ∀ g, rank g ≤ r) (I : Instance rank) (w : Bits) :
    machine rank r ((instanceCodec rank).pack I) w ↔ bitCheck I.u I.P (I.cap r) w := by
  rw [machine,((instanceCodec rank).exactly_iff _ I).mpr rfl]
  simp only [Bool.and_eq_true,fits_iff]
  exact ⟨And.right,fun ok => ⟨bitCheck_size arity ok,ok⟩⟩

theorem machine_iff (arity : ∀ g, rank g ≤ r) (s w : Bits) :
    machine rank r s w ↔
      ∃ I : Instance rank, s = (instanceCodec rank).pack I ∧ bitCheck I.u I.P (I.cap r) w := by
  constructor
  · unfold machine
    split
    · rename_i I e
      exact fun ok => ⟨I,((instanceCodec rank).exactly_iff ..).mp e,
        ((Bool.and_eq_true ..).mp ok).2⟩
    · simp
  · rintro ⟨I,rfl,ok⟩; exact (machine_pack arity I w).mpr ok


/-- A decoded problem pays for every one of its variables, nodes and
    equations in its own input length, including repeated edges. -/
theorem budgets (arity : ∀ g, rank g ≤ r) (I : Instance rank) :
    let l := q + r + ((instanceCodec rank).pack I).length
    maxBits q I.n (I.cap r) r ≤ bitPolynomial l ∧
    checkCost I.n I.m (I.cap r) I.P.assumptions.length I.P.goals.length r ≤ workPolynomial l := by
  intro l
  have size := (instance_bounds rank arity I).1
  unfold Instance.width at size
  have h : I.cap r ≤ certificateBound l l l :=
    certificateBound_mono (by omega) (by omega) (by omega)
  exact ⟨maxBits_mono (by omega) (by omega) h (by omega),
    checkCost_mono (by omega) (by omega) h (by omega) (by omega) (by omega)⟩

theorem machine_size (arity : ∀ g, rank g ≤ r) {s w : Bits}
    (ok : machine rank r s w) : w.length ≤ bitPolynomial (q + r + s.length) := by
  obtain ⟨I,rfl,h⟩ := (machine_iff arity s w).mp ok
  exact Nat.le_trans (bitCheck_size arity h) (budgets arity I).1

/-- The meter measures the graph phase only, after parsing. The bound
    is uniform over all bitstrings supplied as witnesses. -/
theorem meter_spec (arity : ∀ g, rank g ≤ r) (s w : Bits) :
    (meter arity s w).1 = machine rank r s w ∧
    (meter arity s w).2 ≤ workPolynomial (q + r + s.length) := by
  unfold meter machine
  cases e : (instanceCodec rank).exactly s with
  | none => exact ⟨rfl,Nat.zero_le _⟩
  | some I =>
    have width := ((instanceCodec rank).exactly_iff ..).mp e
    dsimp only
    cases fits (maxBits q I.n (I.cap r) r) w with
    | false => exact ⟨rfl,Nat.zero_le _⟩
    | true =>
      have h := measured_spec arity I.u I.P (I.cap r) w
      exact ⟨h.1,Nat.le_trans h.2 (width ▸ (budgets arity I).2)⟩

end JCA.DAG
