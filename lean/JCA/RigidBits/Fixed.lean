import JCA.RigidBits.Languages
import JCA.FixedAlias.Stream

namespace JCA.RigidBits.Fixed
open DAG Chains Turing Turing.Diagonal
open Tiny (Frame Code)
open TinyRigid (Xv Yv)
open FixedAlias (aliasRule)

/-- A single fixed first row. Its hypothesis identifies f(f(a,a),a)
    with a, and its goal identifies y with f(x,x). -/
def first : Row := ([aliasRule],Yv,.fork Xv Xv)
def initial := row.pack first

theorem initial_bits : initial =
    [true,false, true,true,false,false,false,false, false,true,true,
      true,false,true,false,false,true,false] := rfl

theorem initial_size : initial.length = 18 := rfl

theorem starts (f : Frame) : (Tiny.encode f).take 18 = initial ↔ f.left = [aliasRule] := by
  let l : Row := (f.left,Yv,.fork Xv Xv)
  let rest := row.pack (fields f.problem).2
  change (row.pack l ++ rest).take initial.length = initial ↔ _
  constructor
  · intro e
    have eq := List.take_append_drop initial.length (row.pack l ++ rest)
    rw [e] at eq
    have u := (row.spec _ l rest).mpr (rfl : row.pack l ++ rest = _)
    have v := (row.spec _ first _).mpr eq.symm
    exact congrArg Prod.fst (Prod.mk.inj (Option.some.inj (u.symm.trans v))).1
  · intro h
    have e : l = first := by simp [l,first,h]
    rw [e]
    exact List.take_left

def Yes (s : Bits) := s.take 18 = initial ∧ Tiny.Yes s

theorem encode_iff (f : Frame) : Yes (Tiny.encode f) ↔ f.left = [aliasRule] ∧ f.Query := by
  rw [Yes,starts,Tiny.encode_iff]

def verify (s t : Bits) := decide (s.take 18 = initial) && Tiny.verify s t
def seek (s : Bits) (k : Nat) := if s.take 18 = initial then Tiny.seek s k else none

theorem witnessed (s : Bits) : (∃ t, verify s t = true) ↔ Yes s := by
  simp [Yes,verify,← Tiny.witnessed]

theorem search_iff (s : Bits) : (∃ k, (seek s k).isSome = true) ↔ Yes s := by
  by_cases e : s.take 18 = initial <;> simp [seek,Yes,e,Tiny.search_iff]

theorem seek_sound {s t : Bits} {k : Nat} (h : seek s k = some t) : verify s t = true := by
  rw [seek] at h
  split at h
  · rename_i e
    simp [verify,e,Tiny.seek_sound h]
  · contradiction

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def frame (w : List A) : Frame :=
  ⟨[aliasRule],FixedAlias.hypotheses M qs as true,
    FixedAlias.header M qs as,FixedAlias.input M qs as w⟩

def target (w : List A) := pack (FixedAlias.target M qs as w)

theorem encoded (w : List A) : target M qs as w = Tiny.encode (frame M qs as w) := rfl

theorem valid (w : List A) : Tiny.decode (target M qs as w) = some (frame M qs as w) := by
  rw [encoded,Tiny.roundtrip]

theorem first_bits (w : List A) : (target M qs as w).take 18 = initial := by
  rw [encoded,starts]
  rfl

theorem target_inj {v w : List A} (e : target M qs as v = target M qs as w) : v = w := by
  rw [encoded,encoded] at e
  exact FixedAlias.input_inj M qs as (congrArg Frame.input (Tiny.injective e))

theorem general (w : List A) : RigidBits.Yes (target M qs as w) ↔ M.Halts w :=
  (pack_iff (FixedAlias.target M qs as w)).trans (FixedAlias.target_iff M qs as w)

theorem target_tiny (w : List A) : Tiny.Yes (target M qs as w) ↔ M.Halts w := by
  rw [Tiny.shape,valid,general]
  simp

theorem target_iff (w : List A) : Yes (target M qs as w) ↔ M.Halts w := by
  rw [Yes,first_bits,target_tiny]
  simp

theorem target_search (w : List A) :
    (∃ k, (seek (target M qs as w) k).isSome = true) ↔ M.Halts w :=
  (search_iff _).trans (target_iff M qs as w)

def reduce (p : Program) := pack (FixedAlias.make p)

theorem reduction (p : Program) : Yes (reduce p) ↔ p.Self :=
  target_iff p.machine p.statesCover p.alphabet _

theorem self_witnessed (p : Program) : (∃ t, verify (reduce p) t = true) ↔ p.Self :=
  (witnessed _).trans (reduction p)

theorem self_search (p : Program) : (∃ k, (seek (reduce p) k).isSome = true) ↔ p.Self :=
  (search_iff _).trans (reduction p)

theorem no_complement : ¬ ∃ r : Program, r.Recognizes reduce (fun s => ¬ Yes s) :=
  Diagonal.no_complement reduce Yes reduction

theorem no_decider : ¬ ∃ d : Decider, d.Decides reduce Yes :=
  Diagonal.no_decider reduce Yes reduction

theorem undecidable : ¬ ∃ d : Decider, d.Solves (Diagonal.question reduce Yes) :=
  Diagonal.undecidable reduce Yes reduction

end JCA.RigidBits.Fixed
