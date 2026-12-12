import JCA.SampleDAG.Size

namespace JCA.SampleDAG
open LinearExamples
open Certificate (names)

variable {S X : Type} {rank : S → Nat} {n r : Nat}

/-- The implication may be counted as written instead of measuring
    its shared table. Examples always count all written occurrences. -/
def writtenSize (D C : Constraint rank (Fin n)) (es : Samples rank (Fin n) X) (r : Nat) :=
  n + (Colouring.written D + Colouring.written C) +
    D.length + C.length + es.length + volume (names n) es + r

private theorem full_eq (t : Certificate.Term rank n) : Certificate.full t = pieces t := by
  induction t with
  | hole => rfl
  | node g args ih => simp only [Certificate.full,pieces,ih]

private theorem inventory (D : Constraint rank (Fin n)) :
    (Decision.raw D).length = Colouring.written D := by
  simp only [Decision.raw,List.length_flatMap,List.length_append,full_eq,pieces_length,Colouring.written]

variable [DecidableEq S] [DecidableEq X]

theorem input_size (D C : Constraint rank (Fin n)) (es : Samples rank (Fin n) X) (r : Nat) :
    size (question D C) (es.map encode) r =
      n + (Decision.written D C).nodes.length +
        D.length + C.length + es.length + volume (names n) es + r := by
  simp [size,question,DAG.encodeProblem,DAG.encodeEdges,mass_encode]

theorem input_le (D C : Constraint rank (Fin n)) (es : Samples rank (Fin n) X) (r : Nat) :
    size (question D C) (es.map encode) r ≤ writtenSize D C es r := by
  letI := Decision.termEq (rank := rank) (X := Fin n)
  have small : (Decision.written D C).nodes.length ≤ (Decision.raw (D ++ C)).length :=
    Decision.minimal (Decision.distinct_nodup _) (fun _ m => (Decision.mem_distinct ..).mp m)
  have len : Decision.raw (D ++ C) = Decision.raw D ++ Decision.raw C := List.flatMap_append
  rw [len,List.length_append,inventory,inventory] at small
  rw [input_size]
  unfold writtenSize
  omega

theorem prefix_iff_execute (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (U : Fin n → Prop) [DecidablePred U] (D C : Constraint rank (Fin n))
    {es : Samples rank (Fin n) X} (nd : Independent (names n) es) :
    Prefix U D C es ↔
      ∃ m k, ∃ B : Scheme rank n m k,
        (execute arity (DAG.mask U) (question D C) (es.map encode) B).1 :=
  (raw_certificate A arity U D C nd).trans (admits_iff arity ..)

theorem plain_iff_execute (A : Alphabet rank) (arity : ∀ g, rank g ≤ r)
    (D C : Constraint rank (Fin n)) {es : Samples rank (Fin n) X}
    (nd : Independent (names n) es) :
    Plain D C es ↔
      ∃ m k, ∃ B : Scheme rank n m k,
        (execute arity (DAG.mask (fun _ => False)) (question D C) (es.map encode) B).1 :=
  (plain_certificate A arity D C nd).trans (admits_iff arity ..)

end JCA.SampleDAG
