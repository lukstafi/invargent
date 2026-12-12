import JCA.Rows

namespace JCA.Binary
open BinaryJCA.OneConstant JCA.BinaryMarker

variable {G I H X Y : Type} {L : Layout (G ⊕ I)}

theorem patch_sub (k : Nat) (t u : Bin X) (θ : X → Bin Y) :
    (patched k [t] u).sub θ = patched k [t.sub θ] (u.sub θ) := by
  cases k <;> simp [patched, spineTag, pack, generator, BinaryJCA.Tree.sub, labelSub]

theorem cell_sub (i : I) (u v : Bin X) (θ : X → Bin Y) :
    (cell L i u v).sub θ = cell L i (u.sub θ) (v.sub θ) := by
  simp [cell, suffix_sub]

theorem rewrap (p : Ground L) (j k : Nat) (h : j+k ≤ L.m) :
    wrap j k (cut L (j+k) p) = cut L j p := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    rw [wrap, show j + (k + 1) = j + 1 + k by omega, ih _ (by omega)]
    exact (cut_root L (by omega) p).symm

namespace Problem
variable {R : Problem L H} {i : I} {d : H → Raw}

abbrev Port (R : Problem L H) (i : I) := R.Use i × Bool
def clean : R.Port i → Raw := fun _ => .a

/-- The two slots of a use share a marker. Only this equation matters
    for the forward construction, whatever the contents of the marker. -/
def Other (d : H → Raw) (θ : R.Port i → Raw) :=
  ∀ u : R.Use i, θ (u,true) = patched u.mode [u.tail d] (θ (u,false))

def Half (R : Problem L H) (d : H → Raw) (i : I) (s t : Raw) :=
  ∃ p q : Bin (R.Port i), One p ∧ One q ∧ p.sub clean = s ∧ q.sub clean = t ∧
    ∀ θ, Other d θ → p.sub θ = q.sub θ

theorem Use.half (u : R.Use i) (data : ∀ x, One (d x)) :
    R.Half d i (u.template d) .a := by
  have tail : One (u.tail d) := by
    cases u with
    | hyp => simp [Use.tail]
    | last => simp [Use.tail, one_encode data]
  refine ⟨patched u.mode [constTree (u.tail d)] (.hole (u,false)), .hole (u,true),
    by simp [tail], trivial, ?_, rfl, ?_⟩
  · rw [patch_sub, sub_constTree, const_raw]
    exact patch_atom ..
  · intro θ other
    rw [patch_sub, sub_constTree, const_raw]
    exact (other u).symm

variable {r s t v : Raw}

theorem Half.flip (h : R.Half d i s t) : R.Half d i t s := by
  obtain ⟨p,q,a,b,c,e,f⟩ := h
  exact ⟨q,p,b,a,e,c,fun θ o => (f θ o).symm⟩

theorem Half.fork (h : R.Half d i r s) (k : R.Half d i t v) :
    R.Half d i (.fork r t) (.fork s v) := by
  obtain ⟨p,q,a,b,c,e,f⟩ := h
  obtain ⟨p',q',a',b',c',e',f'⟩ := k
  refine ⟨.fork p p',.fork q q',⟨a,a'⟩,⟨b,b'⟩,?_,?_,?_⟩
  · simp only [BinaryJCA.Tree.sub,c,c']
  · simp only [BinaryJCA.Tree.sub,e,e']
  · intro θ o; simp only [BinaryJCA.Tree.sub,f θ o,f' θ o]

theorem Half.still (a : One r) : R.Half d i r r :=
  ⟨constTree r, constTree r, by simpa, by simpa, by simp, by simp, fun _ _ => rfl⟩

/-- A nonempty path, allowing a stationary step. Each step will become
    one cons cell in each of the two proof coordinates. -/
inductive Moves (R : Problem L H) (d : H → Raw) (i : I) : Raw → Raw → Prop where
  | step {s t} : R.Half d i s t → Moves R d i s t
  | join {s t v} : Moves R d i s t → Moves R d i t v → Moves R d i s v

namespace Moves

theorem flip (h : R.Moves d i s t) : R.Moves d i t s := by
  induction h with
  | step h => exact .step h.flip
  | join _ _ ih jh => exact .join jh ih

theorem ends (h : R.Moves d i s t) : One s ∧ One t := by
  induction h with
  | step h =>
    obtain ⟨p,q,a,b,rfl,rfl,_⟩ := h
    exact ⟨one_sub a (fun _ _ => trivial),one_sub b (fun _ _ => trivial)⟩
  | join _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem left (h : R.Moves d i r s) (a : One t) : R.Moves d i (.fork r t) (.fork s t) := by
  induction h with
  | step h => exact .step (h.fork (.still a))
  | join _ _ ih jh => exact .join ih jh

theorem right (h : R.Moves d i r s) (a : One t) : R.Moves d i (.fork t r) (.fork t s) := by
  induction h with
  | step h => exact .step ((Half.still a).fork h)
  | join _ _ ih jh => exact .join ih jh

theorem fork (h : R.Moves d i r s) (k : R.Moves d i t v) :
    R.Moves d i (.fork r t) (.fork s v) :=
  .join (h.left k.ends.1) (k.right h.ends.2)

theorem packed {n : Nat} {xs ys : Fin n → Raw} (h : ∀ j, R.Moves d i (xs j) (ys j)) :
    R.Moves d i (pack (List.ofFn xs)) (pack (List.ofFn ys)) := by
  induction n with
  | zero => simp only [List.ofFn_zero, pack]; exact .step (.still trivial)
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, pack, pack]
    exact ((h 0).right (t := generator) ⟨trivial,trivial⟩).fork (ih (fun j => h j.succ))

theorem wrapped (h : R.Moves d i r s) (j n : Nat) :
    R.Moves d i (wrap j n r) (wrap j n s) := by
  induction n generalizing j with
  | zero => exact h
  | succ n ih =>
    exact (((ih (j+1)).right (t := generator) ⟨trivial,trivial⟩).left (t := .a) trivial).right (one_label j)

end Moves

theorem Converts.moves (data : ∀ x, One (d x)) {p q : Ground L} (h : R.Converts i p q) :
    R.Moves d i (code L p) (code L q) := by
  induction h with
  | refl => exact .step (.still (one_code _))
  | symm _ ih => exact ih.flip
  | trans _ _ ih jh => exact .join ih jh
  | hyp k mem =>
    have a := (Use.hyp k mem false).half data
    have b := (Use.hyp k mem true).half data
    rw [hyp_template] at a b
    have path := (Moves.join (.step a) (.step b.flip)).wrapped 0 k
    have le := Nat.le_of_lt (R.range i k mem).2
    have eq (t : Ground L) : wrap 0 k (cut L k t) = code L t := by
      simpa using rewrap t 0 k (by omega)
    simpa [eq] using path
  | node g _ ih =>
    exact ((Moves.packed ih).right (one_label (L.tag (.inl g)))).wrapped 0 (L.m - 0)

end Problem
end JCA.Binary

namespace JCA.Binary.Problem

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {i : I}
    {d : H → Raw} {r s : Raw}

/-- A pair of open lists. Their heads differ by a one-cell shift in
    the checking row. In the other row they agree position by position. -/
def Lists (R : Problem L H) (d : H → Raw) (i : I) (head : Raw) :=
  ∃ y z : Bin (R.Port i), One y ∧ One z ∧ y.sub clean = cell L i head (z.sub clean) ∧
    ∀ θ, Other d θ → y.sub θ = z.sub θ

theorem Half.cons (h : R.Half d i r s) (tail : R.Lists d i s) : R.Lists d i r := by
  obtain ⟨p,q,a,b,c,e,f⟩ := h
  obtain ⟨y,z,a',b',c',f'⟩ := tail
  refine ⟨cell L i p y, cell L i q z, by simp [a,a'], by simp [b,b'], ?_, ?_⟩
  · simp only [cell_sub,c,e,c']
  · intro θ o; simp only [cell_sub,f θ o,f' θ o]

theorem Moves.prepend (h : R.Moves d i r s) (tail : R.Lists d i s) : R.Lists d i r := by
  induction h with
  | step h => exact h.cons tail
  | join _ _ ih jh => exact ih (jh tail)

theorem Solves.lists {env : H → Ground L} (sol : R.Solves env) (i : I) :
    R.Lists (fun x => code L (env x)) i
      (encode L (fun x => code L (env x)) (R.lhs i)) := by
  have data := fun x => one_code (env x)
  have path := (sol i).moves data
  rw [code_fill,code_fill] at path
  apply path.prepend
  have last := (Use.last : R.Use i).half data
  rw [last_template] at last
  obtain ⟨p,q,a,b,c,e,f⟩ := last
  exact ⟨p,q,a,b,by rw [e,c],f⟩

end JCA.Binary.Problem
