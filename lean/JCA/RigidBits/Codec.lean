import JCA.RigidBits.Tree

namespace JCA.RigidBits
open DAG Chains
open RigidCode (Instance)

abbrev Row := List (Hyp Unit) × Term Unit Bool × Term Unit Bool
abbrev Fields := Row × Row

def hypotheses := (ground.prod ground).list
def row : Codec Row := hypotheses.prod (term.prod term)
def codec : Codec Fields := row.prod row

def bools : Binary.Cover Bool := ⟨[false,true],by intro b; cases b <;> simp⟩
def singleton : Binary.Cover Unit := ⟨[()],by simp⟩

def fields (I : Instance) : Fields :=
  ((I.rules false,I.lhs false,I.rhs false),(I.rules true,I.lhs true,I.rhs true))

def select (p : Fields) (b : Bool) := if b then p.2 else p.1

/-- The two row names, the constant and the two variable names are
    fixed by the format. Only the hypotheses and goals are written. -/
def restore (p : Fields) : Instance where
  goals := bools
  constants := singleton
  variables := bools
  base := ()
  rules b := (select p b).1
  lhs b := (select p b).2.1
  rhs b := (select p b).2.2

def normalize (I : Instance) := restore (fields I)
def pack (I : Instance) := codec.pack (fields I)
def decode (s : Bits) := (codec.exactly s).map restore

theorem restore_fields (p : Fields) : fields (restore p) = p := rfl
theorem pack_normalize (I : Instance) : pack (normalize I) = pack I := rfl
theorem normalized (I : Instance) : normalize (normalize I) = normalize I := rfl

theorem preserves (I : Instance) (d : Bool → Data Unit) :
    (normalize I).Solves d ↔ I.Solves d := by
  simp [System.Solves,normalize,fields,restore,select,Bool.forall_bool]

theorem roundtrip (I : Instance) : decode (pack I) = some (normalize I) := by
  rw [decode,pack,(codec.exactly_iff ..).mpr rfl]; rfl

theorem decode_iff (s : Bits) (I : Instance) :
    decode s = some I ↔ normalize I = I ∧ s = pack I := by
  constructor
  · intro h
    obtain ⟨p,ok,rfl⟩ := Option.map_eq_some'.mp h
    exact ⟨rfl,(codec.exactly_iff ..).mp ok⟩
  · rintro ⟨eq,rfl⟩; rw [roundtrip,eq]

theorem trailing (I : Instance) (b : Bool) (s : Bits) :
    decode (pack I ++ b :: s) = none := by
  rw [decode,pack,Codec.exactly,(codec.spec _ (fields I) (b :: s)).mpr rfl]
  rfl

theorem truncated {I : Instance} {s t : Bits} {b : Bool}
    (short : pack I = s ++ b :: t) : decode s = none := by
  cases h : decode s with
  | none => rfl
  | some J =>
    have hit := (decode_iff s J).mp h
    have e := roundtrip I
    rw [short,hit.2,trailing] at e
    contradiction

def Yes (s : Bits) := ∃ I, decode s = some I ∧ RigidCode.Yes I

theorem pack_iff (I : Instance) : Yes (pack I) ↔ RigidCode.Yes I := by
  unfold Yes RigidCode.Yes
  rw [roundtrip]
  simp [preserves]

end JCA.RigidBits
