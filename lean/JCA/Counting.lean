import JCA.Encoding

namespace JCA.Binary
open BinaryJCA.OneConstant

variable {G I X H Q : Type} (L : Layout (G ⊕ I))

/-- An algebra of source trees, with c₀ and the right sides of all
    hypotheses already interpreted. fallback 0 and fallback m denote c₀. -/
structure Model (G Q : Type) where
  fallback : Nat → Q
  ops : G → List Q → Q

namespace Model

def project (M : Model G Q) : Algebra (G ⊕ I) Q where
  fallback := M.fallback
  op
    | .inl g, xs => M.ops g xs
    | .inr _, [_,tail] => tail
    | .inr _, _ => M.fallback 0

variable [DecidableEq I] [DecidableEq Q] (M : Model G Q) (i : I) (target : Q)

/-- Cᵢ adds one for a wrong head. Every other Cⱼ resets the counter.
    Such a constructor can occur in an earlier end template. -/
def count : Algebra (G ⊕ I) (Q × Nat) where
  fallback k := (M.fallback k, 0)
  op
    | .inl g, xs => (M.ops g (xs.map Prod.fst), 0)
    | .inr j, [head,tail] =>
      (tail.1, if j = i then tail.2 + (if head.1 = target then 0 else 1) else 0)
    | .inr _, _ => (M.fallback 0, 0)

theorem first : Hom (M.count i target) M.project Prod.fst where
  fallback _ := rfl
  op g xs := by
    cases g with
    | inl => rfl
    | inr j =>
      match xs with
      | [] | [_] | [_,_] | _::_::_::_ => rfl

theorem head_value (d : H → Bin X) (p : Source L H) :
    (decode L (M.count i target) (encode L d p) 0).1 =
      fold L M.ops (fun h => decode L M.project (d h) 0) p := by
  rw [Hom.decode L (M.first i target)]
  exact project_encode L M.project M.ops (fun _ _ => rfl) d p

theorem ground_value (p : Ground L) :
    decode L (M.count i target) (code L p) 0 =
      (fold L M.ops Empty.elim p, 0) := by
  have eq := M.head_value L i target (X := Empty) Empty.elim p
  have empty : (fun x : Empty => decode L M.project (Empty.elim x : Raw) 0) =
      (Empty.elim : Empty → Q) := funext fun x => x.elim
  rw [empty] at eq
  apply Prod.ext eq
  cases p with
  | hole x => exact x.elim
  | node g args =>
    unfold code
    rw [encode, decode_suffix L _ (Nat.zero_le _) _ _ (by simp [rank])]
    rfl

/-- The target computed from the common raw data, without a counter. -/
def goal (d : H → Raw) (p : Source L H) : Q :=
  fold L M.ops (fun h => decode L M.project (d h) 0) p

theorem end_value (binary : ∀ j, L.arity (.inr j) = 2)
    (d : H → Raw) (rhs : I → Source L H) (j : I) :
    let A := M.count i (M.goal L d (rhs i))
    decode L A (cell L j (encode L d (rhs j)) .a) 0 = A.fallback 0 := by
  intro A
  rw [decode_cell L A binary, decode_atom]
  by_cases eq : j = i
  · subst j
    have head := M.head_value L i (M.goal L d (rhs i)) d (rhs i)
    change (decode L A (encode L d (rhs i)) 0).1 = M.goal L d (rhs i) at head
    change (_, if i = i then 0 + (if (decode L A (encode L d (rhs i)) 0).1 =
      M.goal L d (rhs i) then 0 else 1) else 0) = (_, 0)
    simp [head]
    rfl
  · simp [A, count, eq]

end Model
end JCA.Binary
