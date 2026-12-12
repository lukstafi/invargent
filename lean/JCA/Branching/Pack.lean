import JCA.Branching.Bundle

namespace JCA.Branching
open Pattern Binary.Signature

variable {S V I : Type} {r : S → Nat}

def merge : Constraint arity V → Eqn arity V
  | [] => ⟨leaf,leaf⟩
  | e :: es =>
    let tail := merge es
    ⟨fork e.lhs tail.lhs, fork e.rhs tail.rhs⟩

def packed (es : Constraint arity V) := [merge es]

@[simp] theorem packed_length (es : Constraint arity V) : (packed es).length = 1 := rfl

namespace Frames
variable {F : Frames arity r} (keep : F.Keeps)
include keep

theorem split_fork (g : V → Tree r) (u v w z : Term V) :
    (F.term (fork u v)).eval g = (F.term (fork w z)).eval g ↔
      (F.term u).eval g = (F.term w).eval g ∧ (F.term v).eval g = (F.term z).eval g := by
  simp only [fork,term,eval_sub]
  constructor
  · exact fun h => ⟨recover (keep true ⟨0,by decide⟩) h,recover (keep true ⟨1,by decide⟩) h⟩
  · rintro ⟨l,r⟩
    apply congr_eval
    intro i _
    split <;> assumption

theorem unpack_terms (es : Constraint arity V) (g : V → Tree r) :
    Holds (F.translate (packed es)) g ↔ Holds (F.translate es) g := by
  simp only [packed,Holds,translate,List.forall_mem_map,List.forall_mem_singleton,eqn]
  induction es with
  | nil => simp [merge]
  | cons e es ih =>
    rw [merge]
    simp only [List.forall_mem_cons,split_fork keep,ih]

theorem packed_iff (D C : I → Constraint arity V) :
    HasAnswer (fun i => F.translate (packed (D i))) (fun i => F.translate (packed (C i))) ↔
      HasAnswer (fun i => F.translate (D i)) (fun i => F.translate (C i)) := by
  simp only [HasAnswer,Answers,unpack_terms keep]

theorem prefix_packed_iff {n : Nat} (U : Fin n → Prop) (D C : I → Constraint arity (Fin n)) :
    HasPrefixAnswer U (fun i => F.translate (packed (D i))) (fun i => F.translate (packed (C i))) ↔
      HasPrefixAnswer U (fun i => F.translate (D i)) (fun i => F.translate (C i)) := by
  simp only [HasPrefixAnswer,Answers,unpack_terms keep]

end Frames

theorem packed_iff (D C : I → Constraint arity V) :
    HasAnswer (fun i => packed (D i)) (fun i => packed (C i)) ↔ HasAnswer D C := by
  simpa only [id_translate] using Frames.packed_iff (id_keeps arity) D C

end JCA.Branching
