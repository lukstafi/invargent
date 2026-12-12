import JCA.RigidBits.Shape
import JCA.RigidBits.Bound
import JCA.TinyRigid.RuleBound

namespace JCA.RigidBits.Tiny
open Turing Turing.Diagonal DAG
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def frame (w : List A) : Frame :=
  ⟨TinyRigid.reduced M qs as false,TinyRigid.reduced M qs as true,
    TinyRigid.header M qs as,TinyRigid.input M qs as w⟩

def target (w : List A) := pack (TinyRigid.target M qs as w)

theorem encoded (w : List A) : target M qs as w = encode (frame M qs as w) := rfl

theorem valid (w : List A) : decode (target M qs as w) = some (frame M qs as w) :=
  by rw [encoded,roundtrip]

theorem target_inj {v w : List A} (e : target M qs as v = target M qs as w) : v = w := by
  rw [encoded,encoded] at e
  exact TinyRigid.input_inj M qs as (congrArg Frame.input (injective e))

theorem target_unrestricted (w : List A) :
    RigidBits.Yes (target M qs as w) ↔ M.Halts w :=
  (pack_iff (TinyRigid.target M qs as w)).trans (TinyRigid.target_iff M qs as w)

theorem target_iff (w : List A) : Yes (target M qs as w) ↔ M.Halts w := by
  rw [shape,valid,target_unrestricted]
  simp

theorem target_search (w : List A) :
    (∃ k, (seek (target M qs as w) k).isSome = true) ↔ M.Halts w :=
  (search_iff _).trans (target_iff M qs as w)

theorem target_bound (w : List A) :
    (target M qs as w).length ≤ bitBound qs.items.length as.items.length w.length :=
  Nat.le_trans (written_bound _) (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (TinyRigid.target_bound M qs as w)) _)

def reduce (p : Program) := pack (TinyRigid.make p)

theorem reduction (p : Program) : Yes (reduce p) ↔ p.Self :=
  target_iff p.machine p.statesCover p.alphabet _

theorem general (p : Program) : RigidBits.Yes (reduce p) ↔ p.Self :=
  (pack_iff (TinyRigid.make p)).trans (TinyRigid.self_iff p)

theorem reduce_bound (p : Program) :
    (reduce p).length ≤ bitBound p.statesCover.items.length p.alphabet.items.length
      (p.word p.encode).length := target_bound p.machine p.statesCover p.alphabet _

theorem self_witnessed (p : Program) :
    (∃ t, verify (reduce p) t = true) ↔ p.Self :=
  (witnessed _).trans (reduction p)

theorem self_search (p : Program) :
    (∃ k, (seek (reduce p) k).isSome = true) ↔ p.Self :=
  (search_iff _).trans (reduction p)

theorem no_complement : ¬ ∃ r : Program, r.Recognizes reduce (fun s => ¬ Yes s) :=
  Diagonal.no_complement reduce Yes reduction

theorem no_decider : ¬ ∃ d : Decider, d.Decides reduce Yes :=
  Diagonal.no_decider reduce Yes reduction

theorem undecidable : ¬ ∃ d : Decider, d.Solves (Diagonal.question reduce Yes) :=
  Diagonal.undecidable reduce Yes reduction

theorem pipeline (solve : Bits → Bool) (ok : ∀ f, solve (encode f) = true ↔ f.Query) :
    ¬ ∃ d : Decider, ∀ p, d.Reports p.encode (solve (reduce p)) := by
  let form := fun p : Program => frame p.machine p.statesCover p.alphabet (p.word p.encode)
  have e (p : Program) : (form p).Query ↔ p.Self :=
    (encode_iff (form p)).symm.trans (reduction p)
  exact Diagonal.pipeline form Frame.Query encode solve e ok

end JCA.RigidBits.Tiny
