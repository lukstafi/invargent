import JCA.RigidBits.Codec

namespace JCA.RigidBits
open Chains
open RigidCode (Instance)
variable {X : Type}

/-- Variables, constants and binary constructors each occupy one
    node. A hypothesis contains two ground terms. -/
def nodes : Data X → Nat
  | .leaf _ => 1
  | .fork x y => nodes x + nodes y + 1

def extra : Term Unit Bool → Nat
  | .leaf (.inl _) => 1
  | .leaf (.inr _) => 2
  | .fork x y => extra x + extra y

def written (H : List (Hyp Unit)) : Nat := (H.map fun e => nodes e.1 + nodes e.2).sum
def width (r : Row) :=
  1 + r.1.length + written r.1 + nodes r.2.1 + nodes r.2.2
def tags (r : Row) := extra r.2.1 + extra r.2.2
def volume (I : Instance) := width (fields I).1 + width (fields I).2

theorem ground_size (p : Data Unit) : (ground.pack p).length = nodes p := by
  change (bits unit p).length = _
  induction p with
  | leaf => rfl
  | fork x y ih jh =>
    rw [bits_fork,List.length_cons,List.length_append,ih,jh,nodes]

theorem term_size (p : Term Unit Bool) : (term.pack p).length = nodes p + extra p := by
  change (bits (DAG.Codec.sum unit DAG.Codec.bool) p).length = _
  induction p with
  | leaf c => cases c <;> rfl
  | fork x y ih jh =>
    rw [bits_fork,List.length_cons,List.length_append,ih,jh,nodes,extra]
    omega

theorem hypothesis_size (H : List (Hyp Unit)) :
    (hypotheses.pack H).length = H.length + 1 + written H := by
  have total : (H.flatMap (ground.prod ground).pack).length = written H := by
    induction H with
    | nil => rfl
    | cons e H ih =>
      rw [List.flatMap_cons,List.length_append,ih]
      change (ground.pack e.1 ++ ground.pack e.2).length + _ = _
      rw [List.length_append,ground_size,ground_size]
      rfl
  let v : Vector (Hyp Unit) H.length := ⟨H.toArray,List.size_toArray⟩
  change (DAG.Codec.nat.pack H.length ++ v.toList.flatMap (ground.prod ground).pack).length = _
  simp [v,total]

theorem row_size (r : Row) : (row.pack r).length = width r + tags r := by
  change (hypotheses.pack r.1 ++ (term.pack r.2.1 ++ term.pack r.2.2)).length = _
  rw [List.length_append,List.length_append,hypothesis_size,term_size,term_size,width,tags]
  omega

/-- The two row headers contribute one terminator each plus one bit
    per hypothesis. Only the four open sides carry additional leaf bits. -/
theorem size (I : Instance) :
    (pack I).length = volume I + tags (fields I).1 + tags (fields I).2 := by
  change (row.pack (fields I).1 ++ row.pack (fields I).2).length = _
  rw [List.length_append,row_size,row_size,volume]
  omega

theorem extra_bound (p : Term Unit Bool) : extra p ≤ nodes p + 1 := by
  induction p with
  | leaf c => cases c <;> simp [extra,nodes]
  | fork p q i j => rw [extra,nodes]; omega

theorem tag_bound (r : Row) : tags r ≤ width r + 1 := by
  have := extra_bound r.2.1
  have := extra_bound r.2.2
  unfold tags width
  omega

theorem bounds (I : Instance) : volume I ≤ (pack I).length ∧ (pack I).length ≤ 2 * volume I + 2 := by
  rw [size,volume]
  have := tag_bound (fields I).1
  have := tag_bound (fields I).2
  omega

end JCA.RigidBits
