import JCA.RationalTrees.Network

namespace JCA.RationalTrees

/-- The finite binary shape of a watched tree. -/
inductive Shape where
  | bud
  | fork (l r : Shape)

variable {X : Type}

def Shape.plain : Shape → T X
  | .bud => atom
  | .fork l r => RationalTrees.fork l.plain r.plain

def paint (m : Monitor X) (b : Bool) (i : Idx) : Shape → T X
  | .bud => leaf m b i
  | .fork l r => fork (paint m b i l) (paint m b i r)

theorem has_shape {x : T X} (ok : Old x) : ∃ s : Shape, s.plain = x := by
  obtain ⟨t,rfl⟩ := ok
  induction t with
  | node g args ih =>
    rw [RationalTransfer.embed]
    cases g
    · refine ⟨.bud,?_⟩
      rw [Shape.plain,atom]
      apply congrArg
      funext i; exact nomatch i
    · obtain ⟨l,hl⟩ := ih ⟨0,by decide⟩
      obtain ⟨r,hr⟩ := ih ⟨1,by decide⟩
      refine ⟨.fork l r,?_⟩
      rw [Shape.plain,hl,hr,fork]
      apply congrArg
      funext i
      have size : i.val < 2 := i.isLt
      have pair : i = ⟨0,by simp [original,arity]⟩ ∨ i = ⟨1,by simp [original,arity]⟩ := by
        simp only [Fin.ext_iff]; omega
      rcases pair with rfl|rfl <;> rfl

namespace Shape

/-- A step may replace a chosen set of leaves by forks. -/
inductive Grow : Shape → Shape → Prop
  | keep : Grow .bud .bud
  | split : Grow .bud (.fork .bud .bud)
  | fork {l r u v} : Grow l u → Grow r v → Grow (.fork l r) (.fork u v)

theorem Grow.still (s) : Grow s s := by
  induction s with
  | bud => exact .keep
  | fork _ _ a b => exact .fork a b

inductive Path : Shape → Shape → Prop
  | done (s) : Path s s
  | step {s u t} : Grow s u → Path u t → Path s t

variable {s u t : Shape}

theorem Path.trans (a : Path s u) (b : Path u t) : Path s t := by
  induction a with
  | done => exact b
  | step g _ ih => exact .step g (ih b)

theorem Path.left (a : Path s t) (r : Shape) : Path (.fork s r) (.fork t r) := by
  induction a with
  | done => exact .done _
  | step g _ ih => exact .step (.fork g (.still r)) ih

theorem Path.right (a : Path s t) (l : Shape) : Path (.fork l s) (.fork l t) := by
  induction a with
  | done => exact .done _
  | step g _ ih => exact .step (.fork (.still l) g) ih

theorem grow (s : Shape) : Path .bud s := by
  induction s with
  | bud => exact .done _
  | fork l r ih jh =>
    exact .step .split ((ih.left .bud).trans (jh.right l))

end Shape
end JCA.RationalTrees
