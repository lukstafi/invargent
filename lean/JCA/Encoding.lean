import JCA.Decoder
import Prefix

namespace JCA.Binary
open BinaryJCA.OneConstant

abbrev Bin := BinaryJCA.Tree
abbrev Raw := Bin Empty

variable {G I X H Q : Type} (L : Layout (G ⊕ I))

/-- A left letter is an original symbol. A right letter is one of the
    fresh binary list constructors Cᵢ. The list terminator N is the atom. -/
def rank (g : G) := L.arity (.inl g)
abbrev Source (H : Type) := Pattern (rank L) H
abbrev Ground := Source L Empty

theorem map_ofFn {α β : Type} {n : Nat} (f : α → β) (a : Fin n → α) :
    (List.ofFn a).map f = List.ofFn (fun i => f (a i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.ofFn_succ, ih]

def encode (d : H → Bin X) : Source L H → Bin X
  | .hole x => d x
  | .node g args =>
    suffix L 0 (.inl g) (List.ofFn fun i => encode d (args i))

def code (p : Ground L) := encode L (X := Empty) Empty.elim p

/-- Every ground source tree starts with a letter, even for a constant.
    The caller specifies how many wrappers to remove. -/
def cut (j : Nat) : Ground L → Raw
  | .hole x => nomatch x
  | .node g args => suffix L j (.inl g) (List.ofFn fun i => code L (args i))

def cell (i : I) (head tail : Bin X) := suffix L 0 (.inr i) [head, tail]

theorem labelSub (d : H → Bin X) (a : Nat) : (label a).sub d = label a := by
  induction a <;> simp_all [label, generator, BinaryJCA.Tree.sub]

theorem wrapper_sub (d : H → Bin X) (i n : Nat) (t : Bin H) :
    (wrap i n t).sub d = wrap i n (t.sub d) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [wrap, makeMacro, BinaryJCA.Tree.sub, labelSub, pack, generator, ih]

theorem suffix_sub (d : H → Bin X) (j : Nat) (g : G ⊕ I) (xs : List (Bin H)) :
    (suffix L j g xs).sub d = suffix L j g (xs.map (BinaryJCA.Tree.sub d)) := by
  have packSub (ys : List (Bin H)) :
      (pack ys).sub d = pack (ys.map (BinaryJCA.Tree.sub d)) := by
    induction ys <;> simp_all [pack, generator, BinaryJCA.Tree.sub]
  simp [suffix, wrapper_sub, makeMacro, BinaryJCA.Tree.sub, packSub, labelSub]

theorem encode_sub {B : Type} (d : H → Bin B) (subst : B → Bin X) (p : Source L H) :
    (encode L d p).sub subst = encode L (fun x => (d x).sub subst) p := by
  induction p with
  | hole => rfl
  | node g args ih => simp only [encode, suffix_sub, map_ofFn, ih]

@[simp] theorem cut_zero (p : Ground L) : cut L 0 p = code L p := by
  cases p with
  | hole x => exact x.elim
  | node => rfl

theorem cut_root {j : Nat} (hj : j < L.m) (p : Ground L) :
    cut L j p = makeMacro j [cut L (j+1) p] := by
  cases p with
  | hole x => exact x.elim
  | node => exact suffix_root L hj _ _

def fold (ops : G → List Q → Q) (env : H → Q) : Source L H → Q
  | .hole x => env x
  | .node g args => ops g (List.ofFn fun i => fold ops env (args i))

/-- A homomorphism need only prescribe the action of the original
    symbols here. The data may themselves be arbitrary binary trees. -/
theorem project_encode (M : Algebra (G ⊕ I) Q) (ops : G → List Q → Q)
    (orig : ∀ g xs, M.op (.inl g) xs = ops g xs)
    (d : H → Bin X) (p : Source L H) :
    decode L M (encode L d p) 0 = fold L ops (fun h => decode L M (d h) 0) p := by
  induction p with
  | hole => rfl
  | node g args ih =>
    rw [encode, decode_suffix L M (Nat.zero_le _) _ _ (by simp [rank]), orig]
    simp only [map_ofFn, ih, fold]

theorem decode_cut (M : Algebra (G ⊕ I) Q) {j : Nat} (hj : j ≤ L.m) (p : Ground L) :
    decode L M (cut L j p) j = decode L M (code L p) 0 := by
  cases p with
  | hole x => exact x.elim
  | node g args =>
    rw [cut, decode_suffix L M hj _ _ (by simp [rank])]
    unfold code
    rw [encode, decode_suffix L M (Nat.zero_le _) _ _ (by simp [rank])]

theorem decode_cell (M : Algebra (G ⊕ I) Q) (binary : ∀ i, L.arity (.inr i) = 2)
    (i : I) (head tail : Bin X) :
    decode L M (cell L i head tail) 0 =
      M.op (.inr i) [decode L M head 0, decode L M tail 0] :=
  decode_suffix L M (Nat.zero_le _) _ _ (binary i).symm

end JCA.Binary
