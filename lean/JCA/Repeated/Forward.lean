import JCA.Repeated.Reach

namespace JCA.Repeated.Rules
open Binary BinaryJCA.OneConstant

variable {G H : Type} {L : Layout (G ⊕ Unit)} {k : Nat} (R : Rules L k)

/-- One head term returns the old value on the left and the new one
    on the right. A rule application factors through the shared atom. -/
def Edge (goal s t : Raw) :=
  ∃ q : Bin (Port k), One q ∧ q.sub (R.lcall goal) = s ∧ q.sub R.rcall = t

inductive Walk (goal : Raw) : Raw → Raw → Prop where
  | step {s t} : Edge R goal s t → Walk goal s t
  | join {s t v} : Walk goal s t → Walk goal t v → Walk goal s v

variable {R} {goal s t u v : Raw}

theorem Edge.still (one : One s) : R.Edge goal s s :=
  ⟨constTree s, by simpa,by simp,by simp⟩

theorem Edge.fork (h : R.Edge goal s t) (g : R.Edge goal u v) :
    R.Edge goal (.fork s u) (.fork t v) := by
  obtain ⟨q,one,ls,rt⟩ := h
  obtain ⟨p,two,lu,rv⟩ := g
  exact ⟨.fork q p,⟨one,two⟩,by simp [BinaryJCA.Tree.sub,ls,lu],
    by simp [BinaryJCA.Tree.sub,rt,rv]⟩

theorem Walk.ends (good : One goal) (h : R.Walk goal s t) : One s ∧ One t := by
  induction h with
  | step h =>
    obtain ⟨q,one,rfl,rfl⟩ := h
    exact ⟨one_sub one (fun _ _ => R.one_lcall good _),one_sub one (fun _ _ => R.one_rcall _)⟩
  | join _ _ ih jh => exact ⟨ih.1,jh.2⟩

theorem Walk.left (h : R.Walk goal s t) (fixed : One u) :
    R.Walk goal (.fork s u) (.fork t u) := by
  induction h with
  | step h => exact .step (h.fork (.still fixed))
  | join _ _ ih jh => exact .join ih jh

theorem Walk.right (h : R.Walk goal s t) (fixed : One u) :
    R.Walk goal (.fork u s) (.fork u t) := by
  induction h with
  | step h => exact .step ((Edge.still fixed).fork h)
  | join _ _ ih jh => exact .join ih jh

theorem Walk.fork (good : One goal) (h : R.Walk goal s t) (g : R.Walk goal u v) :
    R.Walk goal (.fork s u) (.fork t v) :=
  .join (h.left (g.ends good).1) (g.right (h.ends good).2)

theorem Walk.packed (good : One goal) {n : Nat} {xs ys : Fin n → Raw}
    (h : ∀ j, R.Walk goal (xs j) (ys j)) :
    R.Walk goal (pack (List.ofFn xs)) (pack (List.ofFn ys)) := by
  induction n with
  | zero => simp only [List.ofFn_zero,pack]; exact .step (.still trivial)
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,pack,pack]
    exact ((h 0).right (u := generator) ⟨trivial,trivial⟩).fork good (ih (fun j => h j.succ))

theorem Walk.wrapped (h : R.Walk goal s t) (j n : Nat) :
    R.Walk goal (wrap j n s) (wrap j n t) := by
  induction n generalizing j with
  | zero => exact h
  | succ n ih =>
    exact (((ih (j+1)).right (u := generator) ⟨trivial,trivial⟩).left
      (u := .a) trivial).right (one_label j)

theorem Walk.rule (R : Rules L k) (i : Fin k) :
    R.Walk goal (code L (R.left i)) (code L (R.right i)) := by
  have first : R.Edge goal (cut L (mode i) (R.left i)) .a :=
    ⟨.hole (Column.enter i).index,trivial,R.lcall_index goal (.enter i),R.rcall_index (.enter i)⟩
  have last : R.Edge goal .a (cut L (mode i) (R.right i)) :=
    ⟨.hole (Column.leave i).index,trivial,R.lcall_index goal (.leave i),R.rcall_index (.leave i)⟩
  have path := (Walk.join (.step first) (.step last)).wrapped 0 (mode i)
  have restore (t : Ground L) : wrap 0 (mode i) (cut L (mode i) t) = code L t := by
    have := R.lt_mode i
    simpa using rewrap t 0 (mode i) (by omega)
  simpa only [restore] using path

theorem Reach.walk (good : One goal) {x y : Ground L} (h : R.Reach x y) :
    R.Walk goal (code L x) (code L y) := by
  induction h with
  | refl => exact .step (.still (one_code _))
  | rule i => exact Walk.rule R i
  | trans _ _ ih jh => exact .join ih jh
  | node g _ ih =>
    exact ((Walk.packed good ih).right (one_label (L.tag (.inl g)))).wrapped 0 (L.m - 0)

theorem last (R : Rules L k) (goal : Raw) : R.ListProof goal goal :=
  ⟨.hole Column.tail.index,trivial,by
    rw [BinaryJCA.Tree.sub,BinaryJCA.Tree.sub,lcall_index,rcall_index]; rfl⟩

theorem Edge.prepend (h : R.Edge goal s t) (tail : R.ListProof t goal) : R.ListProof s goal := by
  obtain ⟨q,one,ls,rt⟩ := h
  obtain ⟨y,ok,eq⟩ := tail
  exact ⟨cell L () q y,by simp [one,ok],by simp only [cell_sub,ls,rt,eq]⟩

theorem Walk.prepend (h : R.Walk goal s t) (tail : R.ListProof t goal) : R.ListProof s goal := by
  induction h with
  | step e => exact e.prepend tail
  | join _ _ ih jh => exact ih (jh tail)

theorem forward {s t : Source L H} (ok : R.Possible s t) : R.Encoded s t := by
  obtain ⟨d,h⟩ := ok
  have path := h.walk (one_code (fill d t))
  rw [code_fill,code_fill] at path
  exact ⟨_,fun _ => one_code _,path.prepend (R.last _)⟩

end JCA.Repeated.Rules
