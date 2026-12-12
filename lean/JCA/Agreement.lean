import JCA.Counting

namespace JCA.Binary
open BinaryJCA.OneConstant JCA.BinaryMarker

variable {G I H Q : Type} {L : Layout (G ⊕ I)}

/-- A two-chained system. Tag 0 is reserved for the end templates.
    Hypotheses shared by equations have the same number. -/
structure Problem (L : Layout (G ⊕ I)) (H : Type) where
  left : Nat → Ground L
  right : Nat → Ground L
  member : I → Nat → Prop
  range : ∀ i j, member i j → 0 < j ∧ j < L.m
  lhs : I → Source L H
  rhs : I → Source L H
  group : I → Bool
  stage : I → Nat
  chain : ∀ j i, group j = group i → stage j ≤ stage i → ∀ k, member j k → member i k
  binary : ∀ i, L.arity (.inr i) = 2

namespace Problem

variable (R : Problem L H)

def Available (i j : I) := R.group j = R.group i ∧ R.stage j ≤ R.stage i

inductive Use (i : I) where
  | hyp (k : Nat) (mem : R.member i k) (right : Bool)
  | last

structure Slot where
  owner : I
  edge : R.Use owner
  patch : Bool

variable {R} {j : I}

def Use.mode : R.Use j → Nat
  | .hyp k _ _ => k
  | .last => 0

theorem Use.lt (u : R.Use j) : u.mode < L.m := by
  cases u with
  | hyp k mem => exact (R.range _ k mem).2
  | last => exact L.positive

def Use.tail (d : H → Raw) : R.Use j → Raw
  | .hyp k _ side => cut L (k+1) (if side then R.right k else R.left k)
  | .last => suffix L 1 (.inr j) [encode L d (R.rhs j), .a]

def Use.template (d : H → Raw) (u : R.Use j) := makeMacro u.mode [u.tail d]

theorem hyp_template (d : H → Raw) (k : Nat) (mem : R.member j k) (side : Bool) :
    (Use.hyp k mem side).template d = cut L k (if side then R.right k else R.left k) :=
  (cut_root L (R.range _ k mem).2 _).symm

theorem last_template (d : H → Raw) (j : I) :
    (Use.last : R.Use j).template d = cell L j (encode L d (R.rhs j)) .a :=
  (suffix_root L L.positive _ _).symm

/-- In the checking row every slot is a. The other row contains either
    the marker alone (q) or a patched template (p'). -/
def Slot.other (p : R.Slot) (d : H → Raw) (tag payload : Raw) :=
  if p.patch then patched p.edge.mode [p.edge.tail d] (mark tag payload)
  else mark tag payload

theorem Slot.opaque (p : R.Slot) (d : H → Raw) (tag payload : Raw) :
    state L.bound (p.other d tag payload) = .opaque := by
  unfold other
  split
  · exact patch_opaque _ _ _ (marked_opaque ..) (Nat.lt_of_lt_of_le p.edge.lt L.room) _
  · rfl

/-- Right sides determine defaults. Only equations in Eᵢ must be valid
    in the algebra used to recover the ith goal. -/
structure Interprets (R : Problem L H) (M : Model G Q) (i : I) : Prop where
  right : ∀ k, R.member i k → fold L M.ops Empty.elim (R.right k) = M.fallback k
  rules : ∀ k, R.member i k →
    fold L M.ops Empty.elim (R.left k) = fold L M.ops Empty.elim (R.right k)

variable [DecidableEq I] [DecidableEq Q] {M : Model G Q} {i : I}

def counter (R : Problem L H) (M : Model G Q) (i : I) (d : H → Raw) :=
  M.count i (M.goal L d (R.rhs i))

theorem template_expected (model : R.Interprets M i) (d : H → Raw)
    (allowed : R.Available i j) (u : R.Use j) :
    decode L (R.counter M i d) (u.template d) u.mode = (R.counter M i d).fallback u.mode := by
  cases u with
  | last => rw [last_template]; exact M.end_value L i R.binary d R.rhs j
  | hyp k mem side =>
    have here := R.chain j i allowed.1 allowed.2 k mem
    rw [hyp_template]
    simp only [Use.mode, counter]
    rw [decode_cut L _ (Nat.le_of_lt (R.range _ _ mem).2), Model.ground_value]
    cases side <;> simp [Model.count, model.rules k here, model.right k here]

/-- FSCD lem:allmodes. The tag and protected tuple are arbitrary.
    In particular they may depend on other slots in the replay. -/
theorem agreement (model : R.Interprets M i) (d : H → Raw) (p : R.Slot)
    (allowed : R.Available i p.owner) (tag payload : Raw) (k : Nat) :
    decode L (R.counter M i d) (p.other d tag payload) k =
      decode L (R.counter M i d) (.a : Raw) k := by
  rw [decode_atom]
  unfold Slot.other
  split
  · rw [decode_patch L _ _ _ _ (marked_opaque ..)]
    by_cases same : p.edge.mode = k
    · subst k
      exact template_expected model d allowed p.edge
    · exact wrong_mode L _ p.edge.lt _ k same
  · exact decode_mark ..

/-- Apply the previously mechanized lifting theorem to the actual decoder
    and the legal slots of this equation. -/
theorem lift_agreement {X : Type} (model : R.Interprets M i) (d : H → Raw)
    (slot : X → R.Slot) (scope : ∀ x, R.Available i (slot x).owner)
    (tag payload : X → Raw) (body : Bin X) (k : Nat) :
    decode L (R.counter M i d) (body.sub (fun x => (slot x).other d (tag x) (payload x))) k =
      decode L (R.counter M i d) (body.sub (fun _ => (.a : Raw))) k :=
  interpret_context L.bound (action L (R.counter M i d)) _ _
    (fun x => (slot x).opaque ..) (fun _ => rfl)
    (fun x => agreement model d (slot x) (scope x) (tag x) (payload x)) body k

/-- The two replay equations force the source equation in the model.
    The proof coordinates have completely arbitrary binary syntax. -/
theorem replay {X : Type} (model : R.Interprets M i) (d : H → Raw)
    (slot : X → R.Slot) (scope : ∀ x, R.Available i (slot x).owner)
    (tag payload : X → Raw) (Y Z : Bin X)
    (checked : Y.sub (fun _ => (.a : Raw)) =
      cell L i (encode L d (R.lhs i)) (Z.sub (fun _ => (.a : Raw))))
    (other : Y.sub (fun x => (slot x).other d (tag x) (payload x)) =
      Z.sub (fun x => (slot x).other d (tag x) (payload x))) :
    M.goal L d (R.lhs i) = M.goal L d (R.rhs i) := by
  let A := R.counter M i d
  let clean := fun _ : X => (.a : Raw)
  have agree := lift_agreement model d slot scope tag payload
  have same : decode L A (Y.sub clean) 0 = decode L A (Z.sub clean) 0 :=
    (agree Y 0).symm.trans ((congrArg (fun t => decode L A t 0) other).trans (agree Z 0))
  unfold clean at same
  rw [checked, decode_cell L A R.binary] at same
  have count := congrArg Prod.snd same
  let n := (decode L A (Z.sub clean) 0).2
  let head := (decode L A (encode L d (R.lhs i)) 0).1
  change (if i = i then n + (if head = M.goal L d (R.rhs i) then 0 else 1) else 0) = n at count
  have eq : head = M.goal L d (R.rhs i) := by
    apply Classical.byContradiction
    intro ne
    simp [ne] at count
  exact (M.head_value L i (M.goal L d (R.rhs i)) d (R.lhs i)).symm.trans eq

end Problem
end JCA.Binary
