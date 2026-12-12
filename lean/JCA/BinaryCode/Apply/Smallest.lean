import JCA.RationalWire.Minimal

namespace JCA.BinaryCode
open RationalReplay RationalWire
open RationalCode (nodes written)

variable {S X Q : Type} {r : S → Nat}

def occurrences (e : Eqn r X) := nodes e.lhs + nodes e.rhs

private theorem packing_bound (K : Code r) (C : Constraint r X) (A : RationalWire.Alphabet r) :
    written C * K.factor + 2*C.length + 2 ≤ occurrences (A.pack C) * K.factor := by
  have scale : 1 ≤ K.factor := Nat.le_trans (by decide) K.positive
  have h := Nat.mul_le_mul_left (2*C.length+2) scale
  rw [Nat.mul_one] at h
  unfold occurrences
  rw [RationalCode.pack_nodes,Nat.add_assoc (written C),Nat.add_mul (written C)]
  omega

theorem Code.compare_pre (K : Code r) (A : RationalWire.Alphabet r) (qs : List Q)
    (l u : Q → Pin r X) :
    occurrences (minimal.pack (premise qs (K.side l u))) ≤
      occurrences (A.pack (premise qs l)) * K.factor := by
  have h := packing_bound K (premise qs l) A
  rw [show (premise qs l).length = qs.length from List.length_map _] at h
  exact Nat.le_trans (K.packed_premise_size minimal qs l u) h

theorem Code.compare_out (K : Code r) (A : RationalWire.Alphabet r)
    (p : Q → Pin r X) {C : Constraint r (Q ⊕ X)} (ok : Ordinary C) :
    occurrences (minimal.pack (K.out p C)) ≤ occurrences (A.pack C) * K.factor :=
  Nat.le_trans (K.packed_ordinary_size minimal p ok) (packing_bound K C A)

variable [DecidableEq X]

theorem compare (xs : Binary.Cover X) (qs : Binary.Cover Q)
    (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X))
    (b : Bool) (ok : Ordinary (C b)) :
    occurrences ((single xs qs p C).D b) ≤
      occurrences ((plain xs qs p C).D b) * (scheme xs).factor ∧
    occurrences ((single xs qs p C).C b) ≤
      occurrences ((plain xs qs p C).C b) * (scheme xs).factor := by
  have pre := (scheme xs).compare_pre (alphabet X) (RationalWire.roster xs qs).items
    (side p b) (side p (!b))
  have post := (scheme xs).compare_out (alphabet X) (side p b) (ok.output xs b)
  cases b <;> exact ⟨pre,post⟩

/-- Compare each of the four binary equations to the corresponding
    equation over the monitor alphabet, counting all term occurrences. -/
theorem smallest_size {I C : Type} [DecidableEq I] [DecidableEq C] (M : Chains.System I C X)
    (b : Bool) :
    let m := 5 + M.compile.coords.items.length * 384
    let k := m*(2*m+10) + 2*m + 14
    occurrences ((smallest M).D b) ≤ occurrences ((target M).D b) * k ∧
    occurrences ((smallest M).C b) ≤ occurrences ((target M).C b) * k := by
  have h := compare M.compile.coords M.compile.slots
    (RationalTransfer.pin M.compile) (RationalTransfer.conclusion M.compile)
    b (Ordinary.source M.compile b)
  rw [scheme_factor] at h
  exact h

end JCA.BinaryCode
