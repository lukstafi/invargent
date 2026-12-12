import JCA.FixedAlias.Reduction

namespace JCA.FixedAlias
open Chains
open TinyRigid (Bin Query)

open Turing TwoRigid
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def token (t : StackLog.Log (compile M qs as)) :=
  code (TinyRigid.P M qs as) (dst false (TwoVars.paint (compile M qs as) 0 t))

def bottom := token M qs as (.leaf .bottom)
def control := token M qs as (.leaf (.state (.main M.initial)))
def letter (a : A) := token M qs as (.leaf (.symbol a))

def push (t : Bin) (c : A) := Data.fork (letter M qs as c) t

/-- The input code is built by one left fold with one constant
    context per letter and a fixed outer frame. -/
def stream (w : List A) : Bin :=
  .fork (.fork (control M qs as) (bottom M qs as))
    (w.foldl (push M qs as) (bottom M qs as))

theorem fold (w : List A) (t : StackLog.Log (compile M qs as)) :
    w.foldl (push M qs as) (token M qs as t) =
      token M qs as (StackLog.extend (compile M qs as) w t) := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih => exact ih (.fork (.leaf (.symbol a)) t)

theorem online (w : List A) : stream M qs as w = input M qs as w := by
  rw [stream,bottom,fold]
  rfl

theorem input_inj {v w : List A} (h : input M qs as v = input M qs as w) : v = w := by
  have d := congrArg (read (TinyRigid.P M qs as)) h
  rw [input,input,decode,decode] at d
  have same := congrArg Reading.tree d
  have e : start M v = start M w := StackLog.record_inj _
    (TwoVars.paint_inj _ (Five.dst_inj (show TinyRigid.raw M qs as v = TinyRigid.raw M qs as w from same)))
  exact congrArg Stacks.Config.right e

theorem stream_inj {v w : List A} (h : stream M qs as v = stream M qs as w) : v = w := by
  rw [online,online] at h
  exact input_inj _ _ _ h

theorem stream_iff (w : List A) :
    Query (hypotheses M qs as) (header M qs as) (stream M qs as w) ↔ M.Halts w := by
  rw [online,halting]

end JCA.FixedAlias
