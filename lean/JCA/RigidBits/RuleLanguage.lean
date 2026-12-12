import JCA.RigidBits.Rules

namespace JCA.RigidBits.Rules
open Turing Turing.Diagonal DAG
open Tiny (Code)
open TinyRigid (Bin)

def body (R : Table) := R.flatMap (ground.prod ground).pack

theorem parts (R : Table) : encode R = Codec.nat.pack R.length ++ body R := by
  let v : Vector (Chains.Hyp Unit) R.length := ⟨R.toArray,List.size_toArray⟩
  change Codec.nat.pack R.length ++ v.toList.flatMap (ground.prod ground).pack = _
  simp [v,body]

theorem fork (l r : Bin) :
    ground.pack (.fork l r) = true :: (ground.pack l ++ ground.pack r) := bits_fork _ _ _

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Machine Q A) (qs : Binary.Cover Q) (as : Binary.Cover A)

def front :=
  Codec.nat.pack ((FixedAlias.rest M qs as).length + 1) ++ ground.pack FixedAlias.G ++
    [true] ++ ground.pack (.fork (FixedAlias.control M qs as) (FixedAlias.bottom M qs as))

def block (a : A) := true :: ground.pack (FixedAlias.letter M qs as a)

def back := ground.pack (FixedAlias.bottom M qs as) ++ body (FixedAlias.rest M qs as)

theorem stacked (w : List A) (t : Bin) :
    ground.pack (w.foldl (FixedAlias.push M qs as) t) =
      w.reverse.flatMap (block M qs as) ++ ground.pack t := by
  induction w generalizing t with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.flatMap_append,FixedAlias.push,fork]
    simp [block]

theorem factorization (w : List A) :
    target M qs as w =
      front M qs as ++ w.reverse.flatMap (block M qs as) ++ back M qs as := by
  rw [target,parts,FixedAlias.list]
  change Codec.nat.pack ((FixedAlias.rest M qs as).length + 1) ++
    ((ground.pack FixedAlias.G ++ ground.pack (FixedAlias.stream M qs as w)) ++
    body (FixedAlias.rest M qs as)) = _
  rw [FixedAlias.stream,fork,stacked]
  simp [front,back]

theorem block_inj {a b : A} (e : block M qs as a = block M qs as b) : a = b := by
  have h : target M qs as [a] = target M qs as [b] := by
    rw [factorization,factorization]
    simp [e]
  exact (List.cons.inj (target_inj M qs as h)).1

theorem block_prefix {a b : A} {s t : Bits}
    (e : block M qs as a ++ s = block M qs as b ++ t) : a = b ∧ s = t := by
  let tree := FixedAlias.letter M qs as
  have ha := (ground.spec _ (tree a) s).mpr (rfl : ground.pack (tree a) ++ s = _)
  have hb := (ground.spec _ (tree b) t).mpr (List.cons.inj e).2
  obtain ⟨same,rfl⟩ := Prod.mk.inj (Option.some.inj (ha.symm.trans hb))
  exact ⟨block_inj M qs as (congrArg (fun p => true :: ground.pack p) same),rfl⟩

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

theorem accepts (p : Program) (w : Bits) : Yes ((compile p).apply w) ↔ p.Accepts w := by
  rw [output,target_iff]
  rfl

/-- The only input is a list of ground hypotheses. Both goals and
    the first hypothesis are constant across source languages. -/
theorem universal (L : Bits → Prop) (h : ∃ p : Program, p.Language L) :
    ∃ c : Code, ∀ w, Yes (c.apply w) ↔ L w := by
  obtain ⟨p,h⟩ := h
  exact ⟨compile p,fun w => (accepts p w).trans (h w)⟩

end JCA.RigidBits.Rules
