import JCA.RigidBits.FixedLanguage
import JCA.FixedAlias.Fixed

/- Both goals and the first hypothesis are now fixed globally.
   The input is only the second list of ground hypotheses. -/
namespace JCA.RigidBits.Rules
open Chains DAG Turing Turing.Diagonal
open FixedAlias (Ask K G aliasRule)
open TinyRigid (Xv Yv)

abbrev Table := List (Hyp Unit)
def encode (R : Table) := hypotheses.pack R
def decode := hypotheses.exactly

theorem decode_iff (s : Bits) (R : Table) : decode s = some R ↔ s = encode R :=
  hypotheses.exactly_iff ..

theorem injective {R S : Table} (e : encode R = encode S) : R = S :=
  Option.some.inj (((decode_iff (encode R) R).mpr rfl).symm.trans ((decode_iff ..).mpr e))

def Yes (s : Bits) := ∃ R, decode s = some R ∧ Ask R

theorem encode_iff (R : Table) : Yes (encode R) ↔ Ask R := by
  simp [Yes,(decode_iff (encode R) R).mpr rfl]

def frame (R : Table) : Tiny.Frame := ⟨[aliasRule],R,K,G⟩

def finish := term.pack Yv ++ term.pack
  (.fork (TreeTest.literal K) (.fork (TreeTest.literal G) Xv))

def embed (s : Bits) := Fixed.initial ++ s ++ finish

theorem overhead (s : Bits) : (embed s).length = s.length + 51 := by
  have h : finish.length = 33 := rfl
  rw [embed,List.length_append,List.length_append,Fixed.initial_size,h]
  omega

theorem embedded (R : Table) : embed (encode R) = pack (FixedAlias.problem R) := by
  change Fixed.initial ++ encode R ++ finish = Fixed.initial ++ (encode R ++ finish)
  exact List.append_assoc ..

theorem embedded_shape (R : Table) : embed (encode R) = Tiny.encode (frame R) :=
  embedded R

theorem question (R : Table) : RigidBits.Yes (embed (encode R)) ↔ Ask R := by
  rw [embedded,pack_iff,FixedAlias.problem_iff]

theorem fixed (R : Table) : Fixed.Yes (embed (encode R)) ↔ Ask R := by
  rw [embedded_shape,Fixed.encode_iff]
  exact and_iff_right rfl

/-- Check the list separately so malformed input can never be read
    into the fixed final goal. -/
theorem shape (s : Bits) : Yes s ↔ (decode s).isSome = true ∧ RigidBits.Yes (embed s) := by
  constructor
  · rintro ⟨R,e,h⟩
    rw [e,(decode_iff ..).mp e,question]
    exact ⟨rfl,h⟩
  · rintro ⟨m,h⟩
    obtain ⟨R,e⟩ := Option.isSome_iff_exists.mp m
    rw [(decode_iff ..).mp e,question] at h
    exact ⟨_,e,h⟩

def verify (s t : Bits) := (decode s).isSome && RigidBits.verify (embed s) t
def seek (s : Bits) (k : Nat) := if (decode s).isSome then RigidBits.seek (embed s) k else none

theorem witnessed (s : Bits) : (∃ t, verify s t = true) ↔ Yes s := by
  simp [shape,verify,← RigidBits.witnessed]

theorem search_iff (s : Bits) : (∃ k, (seek s k).isSome = true) ↔ Yes s := by
  rw [shape,← RigidBits.search_iff]
  cases h : (decode s).isSome <;> simp [seek,h]

theorem seek_sound {s t : Bits} {k : Nat} (h : seek s k = some t) : verify s t = true := by
  rw [seek] at h
  split at h
  · rename_i e
    simp [verify,e,RigidBits.seek_sound h]
  · contradiction

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def target (w : List A) := encode (FixedAlias.list M qs as w)

theorem target_inj {v w : List A} (e : target M qs as v = target M qs as w) : v = w :=
  FixedAlias.list_inj M qs as (injective e)

theorem target_iff (w : List A) : Yes (target M qs as w) ↔ M.Halts w :=
  (encode_iff _).trans (FixedAlias.ask_iff M qs as w)

theorem target_search (w : List A) :
    (∃ k, (seek (target M qs as w) k).isSome = true) ↔ M.Halts w :=
  (search_iff _).trans (target_iff M qs as w)

def reduce (p : Program) := encode (FixedAlias.reduce p)

theorem reduction (p : Program) : Yes (reduce p) ↔ p.Self :=
  (encode_iff _).trans (FixedAlias.self p)

theorem self_search (p : Program) :
    (∃ k, (seek (reduce p) k).isSome = true) ↔ p.Self :=
  (search_iff _).trans (reduction p)

theorem no_complement : ¬ ∃ r : Program, r.Recognizes reduce (fun s => ¬ Yes s) :=
  Diagonal.no_complement reduce Yes reduction

theorem no_decider : ¬ ∃ d : Decider, d.Decides reduce Yes :=
  Diagonal.no_decider reduce Yes reduction

theorem undecidable : ¬ ∃ d : Decider, d.Solves (Diagonal.question reduce Yes) :=
  Diagonal.undecidable reduce Yes reduction

end JCA.RigidBits.Rules
