import JCA.BinaryInput.Terms
import JCA.DAG.Machine

namespace JCA.BinaryInput
open DAG Binary.Signature
variable {n : Nat}

abbrev Question (n : Nat) := RationalWire.Plain arity (Fin n)
abbrev Input := Σ n, Question n

def eqn (n : Nat) : Codec (Eqn arity (Fin n)) :=
  ((term n).prod (term n)).via (fun p => ⟨p.1,p.2⟩) (fun e => (e.lhs,e.rhs))
    (fun _ => rfl) (fun _ => rfl)

def row (n : Nat) := (eqn n).prod (eqn n)

/-- Row zero first, then row one. Each row writes the premise
    before the conclusion and the left side before the right. -/
def plain (n : Nat) : Codec (Question n) :=
  ((row n).prod (row n)).via
    (fun p => ⟨fun b => if b then p.2.1 else p.1.1,fun b => if b then p.2.2 else p.1.2⟩)
    (fun q => ((q.D false,q.C false),(q.D true,q.C true)))
    (fun _ => rfl) (by
      rintro ⟨d,c⟩
      dsimp only
      congr 1 <;> funext b <;> cases b <;> rfl)

/-- A unary header declares n. All eight terms then check that
    their variable indices are strictly below n. -/
def codec : Codec Input := Codec.sigma Codec.nat plain

def decode := codec.exactly

theorem decode_iff (s : Bits) (x : Input) : decode s = some x ↔ s = codec.pack x :=
  codec.exactly_iff s x

theorem roundtrip (x : Input) : decode (codec.pack x) = some x := (decode_iff ..).mpr rfl

theorem injective {x y : Input} (h : codec.pack x = codec.pack y) : x = y := by
  have same := roundtrip x
  rw [h,roundtrip] at same
  exact Option.some.inj same.symm

theorem trailing (x : Input) (b : Bool) (s : Bits) :
    decode (codec.pack x ++ b :: s) = none := by
  rw [decode,Codec.exactly,(codec.spec _ x (b :: s)).mpr rfl]

theorem truncated {x : Input} {s : Bits} {b : Bool} {t : Bits}
    (short : codec.pack x = s ++ b :: t) : decode s = none := by
  cases d : decode s with
  | none => rfl
  | some y =>
    have same : codec.read (codec.pack x) = some (y,b :: t) :=
      (codec.spec ..).mpr (by rw [short,(decode_iff ..).mp d])
    have full := (codec.spec (codec.pack x) x []).mpr (List.append_nil _).symm
    rw [full] at same
    cases same

theorem exact_language (s : Bits) : (decode s).isSome = true ↔ ∃ x, s = codec.pack x := by
  rw [Option.isSome_iff_exists]
  exact exists_congr (fun _ => decode_iff ..)

end JCA.BinaryInput
