import JCA.RigidBits.Fixed

namespace JCA.RigidBits.Fixed
open Turing Turing.Diagonal DAG
open Tiny (literal Code)
open TinyRigid (Bin Xv)
variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def front :=
  (frame M qs as []).start ++ [true] ++
    literal (.fork (FixedAlias.control M qs as) (FixedAlias.bottom M qs as))

def block (a : A) := true :: literal (FixedAlias.letter M qs as a)

def back := literal (FixedAlias.bottom M qs as) ++ term.pack Xv

theorem stacked (w : List A) (t : Bin) :
    literal (w.foldl (FixedAlias.push M qs as) t) =
      w.reverse.flatMap (block M qs as) ++ literal t :=
  Tiny.folded (FixedAlias.letter M qs as) w t

theorem factorization (w : List A) :
    target M qs as w =
      front M qs as ++ w.reverse.flatMap (block M qs as) ++ back M qs as := by
  rw [encoded,Tiny.layout]
  change (frame M qs as []).start ++ literal (FixedAlias.input M qs as w) ++ _ = _
  rw [← FixedAlias.online,FixedAlias.stream,Tiny.lit_fork,stacked]
  simp [front,back]

theorem block_inj {a b : A} (e : block M qs as a = block M qs as b) : a = b := by
  have h : target M qs as [a] = target M qs as [b] := by
    rw [factorization,factorization]
    simp [e]
  exact (List.cons.inj (target_inj M qs as h)).1

theorem block_prefix {a b : A} {s t : Bits}
    (e : block M qs as a ++ s = block M qs as b ++ t) : a = b ∧ s = t := by
  obtain ⟨same,rfl⟩ := Tiny.lit_prefix (List.cons.inj e).2
  exact ⟨block_inj M qs as (congrArg (List.cons true) same),rfl⟩

def compile (p : Program) : Code where
  front := front p.machine p.statesCover p.alphabet
  back := back p.machine p.statesCover p.alphabet
  block b := block p.machine p.statesCover p.alphabet (letter p.extra b)
  unique := by
    intro a b s t e
    have h := block_prefix p.machine p.statesCover p.alphabet
      (a := letter p.extra a) (b := letter p.extra b) (s := s) (t := t) e
    exact ⟨(distinct ..).mp h.1,h.2⟩

theorem output (p : Program) (w : Bits) :
    (compile p).apply w = target p.machine p.statesCover p.alphabet (p.word w) := by
  rw [factorization,Program.word,← List.map_reverse,List.flatMap_map]
  rfl

theorem diagonal (p : Program) : (compile p).apply p.encode = reduce p := output p _

theorem accepts (p : Program) (w : Bits) : Yes ((compile p).apply w) ↔ p.Accepts w := by
  rw [output,target_iff]
  rfl

theorem search_accepts (p : Program) (w : Bits) :
    (∃ k, (seek ((compile p).apply w) k).isSome = true) ↔ p.Accepts w :=
  (search_iff _).trans (accepts p w)

theorem inverse (p : Program) (w : Bits) :
    (compile p).decode (target p.machine p.statesCover p.alphabet (p.word w)) = some w :=
  (Code.decode_iff ..).mpr (output p w).symm

theorem universal (L : Bits → Prop) (h : ∃ p : Program, p.Language L) :
    ∃ c : Code, ∀ w, Yes (c.apply w) ↔ L w := by
  obtain ⟨p,h⟩ := h
  exact ⟨compile p,fun w => (accepts p w).trans (h w)⟩

/-- One code works for all three languages, and the first row of every
    output is identical across all source languages, even on no inputs. -/
theorem universal_fixed (L : Bits → Prop) (h : ∃ p : Program, p.Language L) :
    ∃ c : Code, ∀ w, (c.apply w).take 18 = initial ∧
      (Yes (c.apply w) ↔ L w) ∧ (Tiny.Yes (c.apply w) ↔ L w) ∧ (RigidBits.Yes (c.apply w) ↔ L w) := by
  obtain ⟨p,h⟩ := h
  refine ⟨compile p,fun w => ?_⟩
  rw [output,first_bits,target_iff,target_tiny,general]
  exact ⟨rfl,h w,h w,h w⟩

end JCA.RigidBits.Fixed
