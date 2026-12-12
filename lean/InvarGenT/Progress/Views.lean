import InvarGenT.Progress.Machine

namespace InvarGenT.Progress
open Runtime

/-- One finite observation of a possibly cyclic value. The same choice
    of hidden constructor indices is shared by all the rows of a match. -/
inductive View where
  | leaf (t : Ty)
  | block (t : Ty) (k : Ctor) (fields : Fin k.arity → View)

namespace View

def root : View → Ty
  | .leaf t | .block t .. => t

def plain : Ty → Prop
  | .data .. => False
  | _ => True

/-- At depth zero, a field may remain opaque. A positive observation
    depth forces every data value to reveal its constructor. -/
inductive Legal (declared : Ctor → Prop) (possible : Ty → Prop) :
    Nat → Ty → View → Prop where
  | stop {t} : possible t → Legal declared possible 0 t (.leaf t)
  | scalar {n t} : possible t → plain t → Legal declared possible (n+1) t (.leaf t)
  | block {n} {k : Ctor} (a : k.Public) (b : k.Hidden) {xs : Fin k.arity → View} :
      declared k → k.guard a b →
      (∀ i, Legal declared possible n (k.field a b i) (xs i)) →
      Legal declared possible (n+1) (k.result a) (.block (k.result a) k xs)

variable {V : Type} {heap : Heap V} {mode : Mode} {inv : Invariant} {ext : External}

inductive Describes (heap : Heap V) (R : Relation V) : V → View → Prop where
  | leaf {v t} : R v t → Describes heap R v (.leaf t)
  | block {v t} {k : Ctor} {xs : Fin k.arity → View} {fields : Fin k.arity → V} :
      R v t → heap v = .block k fields →
      (∀ i, Describes heap R (fields i) (xs i)) →
      Describes heap R v (.block t k xs)

theorem Describes.typed {R : Relation V} {v a} (h : Describes heap R v a) : R v a.root := by
  cases h with
  | leaf t | block t _ _ => exact t

theorem observe {declared : Ctor → Prop} {possible : Ty → Prop}
    (coverage : Covered heap declared) (may : ∀ v t, HasAt mode inv ext heap v t → possible t)
    (d : Nat) {v t} (value : HasAt mode inv ext heap v t) :
    ∃ a, Legal declared possible d t a ∧ Describes heap (HasAt mode inv ext heap) v a := by
  induction d generalizing v t with
  | zero => exact ⟨_,.stop (may _ _ value),.leaf value⟩
  | succ d ih =>
    have frame := value.observe
    generalize eq : heap v = node at frame
    cases frame with
    | block a b g typed =>
      obtain ⟨xs,h⟩ := Classical.skolem.mp fun i => ih (typed i)
      exact ⟨_,.block a b (coverage _ _ _ eq) g (fun i => (h i).1),
        .block value eq (fun i => (h i).2)⟩
    | _ => exact ⟨_,.scalar (may _ _ value) trivial,.leaf value⟩

def Live (R : Relation V) : Ty → Prop := fun t => ∃ v, R v t

/-- With real inhabitance on the frontier, stitch any legal observation
    together on the original heap. Fields can come from unrelated values. -/
theorem realize {s : Scope} {M : Machine V} (mem : M.Storage s)
    {d t a} (h : Legal s.ctor (Live (HasAt mode inv ext M.heap)) d t a) :
    ∃ v, HasAt mode inv ext M.heap v t ∧ Describes M.heap (HasAt mode inv ext M.heap) v a := by
  induction h with
  | stop live | scalar live _ =>
    obtain ⟨v,hv⟩ := live
    exact ⟨v,hv,.leaf hv⟩
  | @block n k a b xs known guard _ ih =>
    obtain ⟨fields,h⟩ := Classical.skolem.mp ih
    have eq := mem.block k fields known
    have val : HasAt mode inv ext M.heap (M.block k fields) (k.result a) := by
      apply HasAt.close
      rw [eq]
      exact .block a b guard fun i => (h i).1
    exact ⟨_,val,.block val eq (fun i => (h i).2)⟩

theorem Legal.weaken {small large : Ty → Prop} {declared d t a}
    (h : Legal declared small d t a) (sub : ∀ t, small t → large t) :
    Legal declared large d t a := by
  induction h with
  | stop live => exact .stop (sub _ live)
  | scalar live p => exact .scalar (sub _ live) p
  | block a b known g _ ih => exact .block a b known g ih

end View
end InvarGenT.Progress
