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

/- Run both sides of the complete binary compiler with one ordinary
   slot and no watched coordinates. The first observation is an atom,
   the second a fork. Requesting the atom twice breaks the second row. -/
namespace JCA.BinaryCode.Packed
open RationalTrees RationalReplay RationalWire

def xs : Binary.Cover Empty := ⟨[],fun x => nomatch x⟩
def qs : Binary.Cover Unit := ⟨[()],by simp⟩

def pin (b : Bool) : PinsFor Empty Unit := fun _ =>
  if b then ⟨.fork,fun _ => Pins.atomPin.term⟩ else Pins.atomPin

def demand (ok b : Bool) := premise qs.items (pin (ok && b))
def trial (ok : Bool) := single xs qs pin (demand ok)

def sizes (ok : Bool) :=
  let o := trial ok
  [occurrences (o.D false),occurrences (o.C false),
   occurrences (o.D true),occurrences (o.C true)]

/-- info: ([6, 6, 108, 108], [6, 6, 108, 210]) -/
#guard_msgs in
#eval (sizes false,sizes true)

theorem valid : Admissible pin := by
  constructor
  · intro q h; cases h
  · intro b v q
    cases b
    · exact .atom
    · have eq : ports (pin true) v q = fork atom atom := by
        apply congrArg (Rational.Tree.node (rank := arity) (Letter.fork (X := Empty)))
        funext i
        simp only [fork,ite_self]
        rfl
      rw [eq]
      exact .left .atom
  · exact fun _ _ {_ _} _ _ => Subsingleton.elim _ _

theorem accepts (ok : Bool) : (trial ok).Yes ↔ ok = true := by
  rw [trial,single_iff _ _ _ _ valid,reduction (detects _) (supplies _) valid]
  constructor
  · rintro ⟨_,w,_,_,_,r,_⟩
    have eq := (holds_premise qs.complete (pin (ok && true)) (ports (pin true) w) w).mp r
    cases ok
    · cases (Rational.Tree.node.inj (congrFun eq ())).1
    · rfl
  · rintro rfl
    refine ⟨Empty.elim,Empty.elim,(fun x => nomatch x),(fun x => nomatch x),
      ?_,?_,fun x => nomatch x⟩
    · exact (holds_premise qs.complete (pin false) _ _).mpr rfl
    · exact (holds_premise qs.complete (pin true) _ _).mpr rfl

end JCA.BinaryCode.Packed
