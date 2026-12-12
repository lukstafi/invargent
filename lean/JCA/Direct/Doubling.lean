import JCA.Direct.Short
import JCA.Certificate.Necessary
import JCA.Words.Relations

namespace JCA.Direct.Doubling
open Words

abbrev Port (n : Nat) := Option (Fin (n+1))

variable {S H A : Type} {rank : S → Nat} (s : Signature rank) (n : Nat)

def twice (i : Fin n) : Gate A (Port n) :=
  .product (some i.castSucc) (some i.castSucc) (some i.succ)

def problem : Batch (Letter rank) (Port n) where
  xs := none :: (Monadic.names (n+1)).map some
  cover x := by cases x <;> simp
  gates := .unit none :: .letter s.g none (some 0) :: (Monadic.names n).map (twice n)

def values (a : A) : Port n → List A
  | none => []
  | some i => List.replicate (2^i.val) a

theorem replicate (u v : Nat) (a : A) :
    List.replicate (u + v) a = List.replicate u a ++ List.replicate v a := by
  induction u with
  | zero => simp
  | succ u ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem all_iff (σ : Port n → List (Letter rank)) :
    Gate.All σ (problem s n).gates ↔ σ = values n s.g := by
  simp only [problem,Gate.All,List.forall_mem_cons,List.forall_mem_map,
    Monadic.named,forall_const,twice,Gate.Holds]
  constructor
  · rintro ⟨z,init,step⟩
    funext p
    cases p with
    | none => exact z
    | some i =>
      induction i using Fin.induction with
      | zero => rw [values,← init,z]; rfl
      | succ i ih =>
        rw [values,Fin.val_succ,Nat.pow_succ,Nat.mul_two,replicate,
          ← step i,ih,values]
        rfl
  · rintro rfl
    refine ⟨rfl,rfl,fun i => ?_⟩
    rw [values,values,Fin.val_succ,Nat.pow_succ,Nat.mul_two,replicate]
    rfl

theorem written :
    Words.written s (problem s n) = 97 + 42*n := by
  have fees (xs : List (Fin n)) :
      ((xs.map (twice (A := Letter rank) n)).map Gate.fee).sum = 7 * xs.length := by
    induction xs with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons,List.map_cons,List.sum_cons,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]; rfl
  rw [written_batch]
  simp only [problem,List.map_cons,List.sum_cons,fees,Gate.fee,Monadic.names,List.length_ofFn,
    List.length_cons,List.length_map]
  omega

theorem rows :
    4 + (Single.body (problem s n)).length = 16 + 6*n := by
  have h := row_count (problem s n).xs (problem s n).gates
  simp only [Words.rows,Single.body,List.length_append,List.length_cons,List.length_nil,
    List.length_map,problem,Monadic.names,List.length_ofFn] at *
  omega

variable (mono : Monadic.Mono rank)
include mono

theorem yes : HasAnswer (Single.D (problem s n) s) (Single.C (problem s n) s) := by
  rw [Single.answer_iff,Batch.reduction _ s mono]
  exact ⟨_,(all_iff ..).mpr rfl⟩

theorem unique {P : Words.Wire (Port n) → Pattern rank H}
    (h : Answers (Single.D (problem s n) s) (Single.C (problem s n) s) (inst P)) :
    ∃ m : Bool → H, m false ≠ m true ∧ P = s.model (values n s.g) m := by
  obtain ⟨m,ne,σ,ok,eq⟩ := (problem s n).canonical s mono ((Single.pattern_iff ..).mp h)
  exact ⟨m,ne,by rwa [← (all_iff s n σ).mp ok]⟩

theorem forced_pattern {P : Words.Wire (Port n) → Pattern rank H}
    (h : Answers (Single.D (problem s n) s) (Single.C (problem s n) s) (inst P)) :
    Colouring.size (P (.word (some (Fin.last n)) false)) = 2^n + 1 := by
  obtain ⟨m,_,rfl⟩ := unique s n mono h
  simp [Signature.model,values,Direct.spell_size,Colouring.size]

end JCA.Direct.Doubling

namespace JCA.Direct.Doubling
open Words Certificate
variable {S B : Type} {rank : S → Nat} (s : Signature rank) (n : Nat)

def anchor : Words.Wire (Port n) := .aux (some (Fin.last n)) false
def required := applyWord (List.replicate (2^n) s.g) s.base

theorem required_depth : 2^n + 1 ≤ (required s n).depth := by
  suffices ∀ k, k+1 ≤ (applyWord (List.replicate k s.g) s.base).depth from this _
  intro k
  induction k with
  | zero => simp [Signature.base,applyWord,Tree.depth]
  | succ k ih =>
    rw [List.replicate_succ,applyWord,next]
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih
      (Tree.shallower (rank := rank) (g := s.g.val) (fun _ => applyWord (List.replicate k s.g) s.base) ⟨0,by rw [s.g.property]; decide⟩))

variable (mono : Monadic.Mono rank)
    {E : Constraint rank (Words.Wire (Port n) ⊕ B)}
    (ok : Answers (Single.D (problem s n) s) (Single.C (problem s n) s) (projects E))
include mono ok

theorem all_models (g) (h : projects E g) : g (anchor n) = required s n := by
  obtain ⟨P,pres⟩ := presents_of_sat h
  rw [pres.eq] at ok h
  obtain ⟨m,_,rfl⟩ := unique s n mono ok
  obtain ⟨θ,h⟩ := h
  simpa [anchor,Signature.model,values,required] using h (anchor n)

/-- Private coordinates and shared subterms cannot compress the
    repeated unary constructor below one node per level. -/
theorem forced_graph {nodes : List (Pattern rank (Words.Wire (Port n) ⊕ B))}
    (closed : Closed nodes) (written : Contains nodes E) :
    2^n + 1 ≤ (nodes.filter built).length := by
  obtain ⟨g,m,_⟩ := (ok (.inl (false,false))).1
  exact Nat.le_trans (required_depth s n)
    (projected_depth ⟨s.base,s.a,s.g.val,s.diff⟩ closed written ⟨g,m⟩
      (all_models s n mono ok))

end JCA.Direct.Doubling
