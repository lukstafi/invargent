import JCA.RigidBits.Tiny

namespace JCA.RigidBits.Tiny
open Chains DAG Turing
open TinyRigid (Bin Xv Yv)

def literal (t : Bin) := term.pack (TreeTest.literal t)

theorem fork (l r : Term Unit Bool) :
    term.pack (.fork l r) = true :: (term.pack l ++ term.pack r) := bits_fork _ _ _

theorem lit_fork (l r : Bin) :
    literal (.fork l r) = true :: (literal l ++ literal r) := fork _ _

def Frame.start (f : Frame) : Bits :=
  row.pack (f.left,Yv,.fork Xv Xv) ++ hypotheses.pack f.right ++ term.pack Yv ++
    [true] ++ literal f.header ++ [true]

theorem layout (f : Frame) :
    encode f = f.start ++ literal f.input ++ term.pack Xv := by
  change row.pack (f.left,Yv,.fork Xv Xv) ++
    (hypotheses.pack f.right ++ (term.pack Yv ++ term.pack (.fork (TreeTest.literal f.header)
      (.fork (TreeTest.literal f.input) Xv)))) = _
  rw [fork,fork]
  simp only [Frame.start,literal,List.append_assoc,List.cons_append,List.nil_append]

theorem folded {A : Type} (letter : A → Bin) (w : List A) (t : Bin) :
    literal (w.foldl (fun z a => .fork (letter a) z) t) =
      w.reverse.flatMap (fun a => true :: literal (letter a)) ++ literal t := by
  induction w generalizing t with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.flatMap_append,lit_fork]
    simp

theorem lit_prefix {u v : Bin} {s t : Bits} (e : literal u ++ s = literal v ++ t) :
    literal u = literal v ∧ s = t := by
  let tree (x : Bin) := TreeTest.literal (X := Bool) x
  have ha := (term.spec _ (tree u) s).mpr (rfl : literal u ++ s = _)
  have hb := (term.spec _ (tree v) t).mpr e
  obtain ⟨same,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
  exact ⟨congrArg term.pack same,rfl⟩

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def front :=
  (frame M qs as []).start ++ [true] ++
    literal (.fork (TinyRigid.control M qs as) (TinyRigid.bottom M qs as))

def block (a : A) := true :: literal (TinyRigid.letter M qs as a)

def back := literal (TinyRigid.bottom M qs as) ++ term.pack Xv

theorem stacked (w : List A) (t : Bin) :
    literal (w.foldl (TinyRigid.push M qs as) t) =
      w.reverse.flatMap (block M qs as) ++ literal t :=
  folded (TinyRigid.letter M qs as) w t

/-- For a fixed machine, emit a fixed bit prefix, one block per
    letter from right to left, and a fixed suffix. -/
theorem factorization (w : List A) :
    target M qs as w =
      front M qs as ++ w.reverse.flatMap (block M qs as) ++ back M qs as := by
  rw [encoded,layout]
  change (frame M qs as []).start ++ literal (TinyRigid.input M qs as w) ++ _ = _
  rw [← TinyRigid.online,TinyRigid.stream,lit_fork,stacked]
  simp [front,back]

theorem language (w : List A) :
    Yes (front M qs as ++ w.reverse.flatMap (block M qs as) ++ back M qs as) ↔ M.Halts w := by
  rw [← factorization,target_iff]

theorem block_inj {a b : A} (e : block M qs as a = block M qs as b) : a = b := by
  have h : target M qs as [a] = target M qs as [b] := by
    rw [factorization,factorization]
    simp [e]
  exact (List.cons.inj (target_inj M qs as h)).1

theorem block_prefix {a b : A} {s t : Bits}
    (e : block M qs as a ++ s = block M qs as b ++ t) : a = b ∧ s = t := by
  obtain ⟨same,rfl⟩ := lit_prefix (List.cons.inj e).2
  exact ⟨block_inj M qs as (congrArg (List.cons true) same),rfl⟩

end JCA.RigidBits.Tiny
