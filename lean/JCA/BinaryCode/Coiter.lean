import JCA.Rational

namespace JCA.BinaryCode

variable {S T : Type} {r : S → Nat} {rank : T → Nat}

abbrev Branch (r : S → Nat) (X : Type) := Σ f, Fin (r f) → X

/-- Reflexive subtree order. A descendant can equal its parent on a cycle. -/
inductive Desc : Rational.Tree rank → Rational.Tree rank → Prop where
  | refl (t) : Desc t t
  | child (f : T) (args : Fin (rank f) → Rational.Tree rank) (i : Fin (rank f)) :
      Desc (args i) (Rational.Tree.node f args)
  | trans {x y z} : Desc x y → Desc y z → Desc x z

theorem Desc.mem {x y z : Rational.Tree rank} (h : Desc x y)
    (m : y ∈ Rational.Tree.descendants z) : x ∈ Rational.Tree.descendants z := by
  induction h with
  | refl => exact m
  | child _ _ i => exact Rational.Tree.descendants_child m i
  | trans _ _ ih jh => exact ih (jh m)

/-- To produce one output layer a decoder selects an output symbol
    and a subtree for each child. -/
structure Decoder (rank : T → Nat) (r : S → Nat) where
  step : Rational.Tree rank → Branch r (Rational.Tree rank)
  below : ∀ t i, Desc ((step t).2 i) t

namespace Decoder

variable (D : Decoder rank r)

private def next (t : Rational.Tree rank)
    (x : {s // s ∈ Rational.Tree.descendants t}) :
    Branch r {s // s ∈ Rational.Tree.descendants t} :=
  ⟨(D.step x.val).1, fun i => ⟨_,(D.below x.val i).mem x.property⟩⟩

/-- Decode by coiteration on a finite table of subtrees of the input. -/
noncomputable def decode (t : Rational.Tree rank) : Rational.Tree r :=
  Rational.Tree.coiter (D.next t) (Rational.Tree.descendants t).attach
    (List.mem_attach _) ⟨t,Rational.Tree.mem_descendants _⟩

/-- The table used to close a rational tree does not affect its value. -/
private theorem agree (t : Rational.Tree rank)
    (x : {s // s ∈ Rational.Tree.descendants t}) (p : List Nat) :
    Rational.Tree.observe (D.next t) x p = Rational.Tree.observe D.step x.val p := by
  induction p generalizing x with
  | nil => rfl
  | cons i p ih =>
    rw [Rational.Tree.observe, Rational.Tree.observe]
    unfold next
    simp only
    split
    · exact ih _
    · rfl

theorem observe (t : Rational.Tree rank) :
    (D.decode t).val = Rational.Tree.observe D.step t :=
  funext (D.agree t ⟨t,Rational.Tree.mem_descendants _⟩)

theorem unfold (t : Rational.Tree rank) :
    D.decode t = Rational.Tree.node (D.step t).1 (fun i => D.decode ((D.step t).2 i)) := by
  apply Subtype.ext
  change (D.decode t).val =
    Rational.layer (rank := r) (D.step t).1 (fun i => (D.decode ((D.step t).2 i)).val)
  simp only [D.observe]
  exact Rational.Tree.unfold_observe _ _

end Decoder
end JCA.BinaryCode
