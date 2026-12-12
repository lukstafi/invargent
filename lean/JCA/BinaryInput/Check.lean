import JCA.BinaryInput.Size
import JCA.RationalSearch.Scan

namespace JCA.BinaryInput
open DAG Binary.Signature

def symbols : Binary.Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩
def alphabet : RationalWire.Alphabet arity := ⟨false,rfl,true,rfl⟩

/-- Reject malformed inputs before searching. A successful call
    returns the exact decoded instance and a single answer equation. -/
def seek (s : Bits) (k : Nat) : Option (Σ x : Input, RationalSearch.Packed arity (Fin x.1)) :=
  match decode s with
  | none => none
  | some x =>
    (RationalSearch.scan symbols (RationalSearch.range x.1) alphabet x.2 k).map (Sigma.mk x)

def accept (s : Bits) (k : Nat) := (seek s k).isSome

theorem seek_sound {s : Bits} {k : Nat} {x : Input}
    {a : RationalSearch.Packed arity (Fin x.1)} (h : seek s k = some ⟨x,a⟩) :
    s = codec.pack x ∧ a.1 ≤ k ∧
      ∀ b, RationalReplay.Satisfies [x.2.D b] [x.2.C b] (Rational.projects [a.2]) := by
  rw [seek] at h
  split at h
  · contradiction
  · rename_i y hy
    obtain ⟨u,hit,eq⟩ := Option.map_eq_some'.mp h
    cases eq
    exact ⟨(decode_iff ..).mp hy,RationalSearch.scan_sound _ _ _ _ hit⟩

theorem malformed {s : Bits} (bad : decode s = none) (k : Nat) : accept s k = false := by
  simp [accept,seek,bad]

theorem accept_iff (s : Bits) :
    (∃ k, accept s k = true) ↔ ∃ x : Input, s = codec.pack x ∧ x.2.Yes := by
  constructor
  · rintro ⟨k,ok⟩
    obtain ⟨⟨x,a⟩,hit⟩ := Option.isSome_iff_exists.mp ok
    obtain ⟨eq,_,sat⟩ := seek_sound hit
    exact ⟨x,eq,_,[a.2],sat⟩
  · rintro ⟨x,rfl,h⟩
    obtain ⟨k,all⟩ := (RationalSearch.eventually_always symbols
      (RationalSearch.range x.1) alphabet x.2).mp h
    exact ⟨k,by simp [accept,seek,roundtrip,all k (Nat.le_refl k)]⟩

theorem accept_pack (x : Input) : (∃ k, accept (codec.pack x) k = true) ↔ x.2.Yes := by
  rw [accept_iff]
  constructor
  · rintro ⟨y,eq,h⟩
    rw [injective eq]
    exact h
  · exact fun h => ⟨x,rfl,h⟩

end JCA.BinaryInput
