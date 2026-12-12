import JCA.Constants.Degree

namespace JCA.Constants.Verifier
open DAG Pattern

variable {q n t : Nat} {rank : Fin q → Nat} (only : ∀ s, rank s = 0)

/-- Address each variable and symbol directly, even if unused. -/
def table (n : Nat) : Table rank n (n+q) :=
  tableOf (Fin.addCases (motive := fun _ => Gate rank (Fin n) (Fin (n+q)))
    Gate.input (fun a => .node a fun i => False.elim (by
      have := only a
      have := i.isLt
      omega)))

def label (n : Nat) : Fin (n+q) → Pattern rank (Fin n) :=
  Fin.addCases (motive := fun _ => Pattern rank (Fin n)) hole (fun a => lift (atom a (only a)))

def address : Pattern rank (Fin n) → Fin (n+q)
  | .hole i => i.castAdd q
  | .node a _ => a.natAdd n

@[simp] theorem lookup (p : Pattern rank (Fin n)) : label only n (address p) = p := by
  cases p with
  | hole => simp [address,label]
  | node a args => simpa [address,label] using (leaf_eq only a args).symm

theorem table_denotes (n : Nat) : (DAG.graph (table only n)).Denotes (label only n) := by
  intro i
  rw [table,read_tableOf]
  cases i using Fin.addCases with
  | left i => simp [label,Gate.term]
  | right a => simp [label,Gate.term,leaf_eq only]

def arcs (E : Constraint rank (Fin n)) : Edges (Fin (n+q)) :=
  E.map fun e => (address e.lhs,address e.rhs)

theorem read_arcs (E : Constraint rank (Fin n)) :
    readEdges (label only n) (arcs E) = E := by
  simp [readEdges,arcs,Function.comp_def]

variable (U : Fin n → Prop) [DecidablePred U] (D C : Fin t → Constraint rank (Fin n))

def family : Family rank n (n+q) t :=
  ⟨table only n,Vector.ofFn (fun i => arcs (D i)),Vector.ofFn (fun i => arcs (C i))⟩

theorem represents : (family only D C).Represents D C :=
  ⟨label only n,table_denotes only n,fun i => by simp [family,get_ofFn,read_arcs],
    fun i => by simp [family,get_ofFn,read_arcs]⟩

def queryOf : Query rank := ⟨n,n+q,t,mask U,family only D C⟩
def sourceOf : Bits := (query rank).pack (queryOf only U D C)

def count (D : Fin t → Constraint rank (Fin n)) :=
  ((Family.rows t).map fun i => (D i).length).sum

theorem lengths :
    (family only D C).pooled.assumptions.length = count D ∧
      (family only D C).pooled.goals.length = count C := by
  simp [Family.pooled,family,List.length_flatMap,count,get_ofFn,arcs]

theorem source_size :
    (sourceOf only U D C).length ≤ sourceBits q n (n+q) t (count D) (count C) := by
  obtain ⟨d,c⟩ := lengths only D C
  simpa only [sourceOf,queryOf,d,c] using (query_bounds only (queryOf only U D C)).2

theorem source_iff (A : Alphabet rank) :
    Language rank (sourceOf only U D C) ↔ HasPrefixAnswer U D C := by
  have h := language_pack only A (queryOf only U D C) (D := D) (C := C) (represents only D C)
  simpa only [sourceOf,queryOf,universal_mask] using h

theorem raw_machine (A : Alphabet rank) :
    HasPrefixAnswer U D C ↔ ∃ w : Bits, w.length ≤ bits q n ∧
      (execute only (sourceOf only U D C) w).1 := by
  have test := bit_certificate only A (mask U) (represents only D C)
  rw [universal_mask] at test
  rw [test]
  apply exists_congr
  intro w
  apply and_congr_right
  intro _
  rw [(polynomial_verifier only A _).1 w |>.1,sourceOf,machine_pack only]
  rfl

end JCA.Constants.Verifier
