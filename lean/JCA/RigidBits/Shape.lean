import JCA.RigidBits.Search
import JCA.TinyRigid.Reduction

/- The language with the two right sides f(x,x) and f(c,f(w,x)).
   Both left sides are y. The parameters c and w are ground. -/
namespace JCA.RigidBits.Tiny
open Chains DAG
open TinyRigid (Bin)

structure Frame where
  left : List (Hyp Unit)
  right : List (Hyp Unit)
  header : Bin
  input : Bin
  deriving DecidableEq

def Frame.rules (f : Frame) (b : Bool) := if b then f.right else f.left
def Frame.problem (f : Frame) :=
  TinyRigid.system singleton () f.rules f.header f.input
def Frame.Query (f : Frame) := TinyRigid.Query f.rules f.header f.input
def encode (f : Frame) := pack f.problem

/-- Extract a candidate frame. Checking its fields against the parsed
    fields below rules out variables inside either ground parameter. -/
def extract (p : Fields) : Frame :=
  let groundPart := value (X := Bool) (fun _ => Data.leaf ())
  match p.2.2.2 with
  | .fork c (.fork w _) => ⟨p.1.1,p.2.1,groundPart c,groundPart w⟩
  | _ => ⟨p.1.1,p.2.1,.leaf (),.leaf ()⟩

theorem extracted (f : Frame) : extract (fields f.problem) = f := by
  change Frame.mk f.left f.right
    (value (X := Bool) (fun _ => .leaf ()) (TreeTest.literal f.header))
    (value (X := Bool) (fun _ => .leaf ()) (TreeTest.literal f.input)) = _
  rw [TreeTest.value_literal,TreeTest.value_literal]

private def rowEq : DecidableEq Row := inferInstance

def decode (s : Bits) : Option Frame := do
  let p ← codec.exactly s
  let f := extract p
  letI : DecidableEq Row := rowEq
  if fields f.problem = p then some f else none

theorem decode_iff (s : Bits) (f : Frame) : decode s = some f ↔ s = encode f := by
  constructor
  · intro h
    obtain ⟨p,ok,e⟩ := Option.bind_eq_some.mp h
    dsimp only at e
    split at e
    · rename_i he
      cases e
      rw [(codec.exactly_iff ..).mp ok]
      exact congrArg codec.pack he.symm
    · contradiction
  · rintro rfl
    rw [decode,encode,pack,(codec.exactly_iff ..).mpr rfl]
    simp [extracted]

theorem roundtrip (f : Frame) : decode (encode f) = some f := (decode_iff ..).mpr rfl

theorem injective {f g : Frame} (e : encode f = encode g) : f = g :=
  Option.some.inj ((roundtrip f).symm.trans ((decode_iff ..).mpr e))

def Yes (s : Bits) := ∃ f, decode s = some f ∧ f.Query

theorem encode_iff (f : Frame) : Yes (encode f) ↔ f.Query := by
  simp [Yes,roundtrip]

theorem unrestricted (f : Frame) : RigidBits.Yes (encode f) ↔ f.Query :=
  (pack_iff _).trans (TinyRigid.query_iff ..)

theorem shape (s : Bits) : Yes s ↔ (decode s).isSome = true ∧ RigidBits.Yes s := by
  constructor
  · rintro ⟨f,h,ok⟩
    rw [(decode_iff ..).mp h,roundtrip,unrestricted]
    exact ⟨rfl,ok⟩
  · rintro ⟨h,ok⟩
    obtain ⟨f,h⟩ := Option.isSome_iff_exists.mp h
    rw [(decode_iff ..).mp h,encode_iff,← unrestricted,← (decode_iff ..).mp h]
    exact ok

def verify (s t : Bits) := (decode s).isSome && RigidBits.verify s t

def seek (s : Bits) (k : Nat) := if (decode s).isSome then RigidBits.seek s k else none

theorem witnessed (s : Bits) : (∃ t, verify s t = true) ↔ Yes s := by
  rw [shape,← RigidBits.witnessed]
  simp [verify]

theorem search_iff (s : Bits) : (∃ k, (seek s k).isSome = true) ↔ Yes s := by
  rw [shape,← RigidBits.search_iff]
  cases h : (decode s).isSome <;> simp [seek,h]

theorem seek_sound {s t : Bits} {k : Nat} (h : seek s k = some t) :
    verify s t = true := by
  rw [seek] at h
  split at h
  · rename_i e
    simp [verify,e,RigidBits.seek_sound h]
  · contradiction

end JCA.RigidBits.Tiny
