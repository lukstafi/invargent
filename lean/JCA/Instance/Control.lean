import JCA.Instance.Reduction

/- One variable x, two constants a and b, and a goal in each group.
   Both x = a and x = b have separate solutions. Adding a = b to the
   first goal alone gives a common solution, x := b. -/
namespace JCA.Binary.Control

def bits : Cover Bool := ⟨[false,true], by intro b; cases b <;> simp⟩
def alphabet := layout bits bits (fun _ => 0) 1

def atom {X : Type} (b : Bool) : Source alphabet X :=
  .node b fun j => Fin.elim0 j

def test (enabled : Bool) : Problem alphabet Unit where
  left _ := atom false
  right _ := atom true
  member i k := k = 1 ∧ i = false ∧ enabled = true
  range := by
    rintro _ _ ⟨rfl,_,_⟩
    exact ⟨by decide,by decide⟩
  lhs _ := .hole ()
  rhs i := atom i
  group i := i
  stage _ := 0
  chain := by
    intro j i eq
    subst i
    exact fun _ _ h => h
  binary _ := rfl

def table (enabled : Bool) : (test enabled).Index where
  goals := bits
  data := ⟨[()],fun _ => .head _⟩
  checks i k := inferInstanceAs (Decidable (k = 1 ∧ i = false ∧ enabled = true))

/-- Each goal has two end slots. Activating the hypothesis adds two
    half-steps, each with its own pair of slots. -/
theorem counts :
    (table false).slots.items.length = 4 ∧ (table true).slots.items.length = 8 ∧
    (table false).variables.items.length = 9 ∧ (table true).variables.items.length = 13 :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem eval_rhs (env : Unit → Ground alphabet) (enabled i : Bool) :
    fill env ((test enabled).rhs i) = atom i := by
  change fill env (atom i) = atom i
  rw [atom, fill, atom]
  exact congrArg (Pattern.node i) (funext fun j => Fin.elim0 j)

theorem separate (i : Bool) :
    ∃ env, (test false).Converts i (fill env ((test false).lhs i))
      (fill env ((test false).rhs i)) := by
  refine ⟨fun _ => atom i, ?_⟩
  rw [eval_rhs]
  exact .refl _

private theorem rigid {i : Bool} {s t : Ground alphabet} (h : (test false).Converts i s t) :
    s = t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | hyp _ mem => exact Bool.false_ne_true mem.2.2 |>.elim
  | node g _ ih => exact congrArg (Pattern.node g) (funext ih)

theorem no_common_answer :
    ¬ ∃ (X : Type) (p : (test false).Var → Bin X), PatternAnswer (table false).reduce p := by
  rw [(table false).reduce_iff (atom false)]
  rintro ⟨env,h⟩
  have a : env () = atom false := (rigid (h false)).trans (eval_rhs _ _ _)
  have b : env () = atom true := (rigid (h true)).trans (eval_rhs _ _ _)
  exact Bool.false_ne_true (Pattern.node.inj (a.symm.trans b)).1

theorem with_hypothesis :
    ∃ (X : Type) (p : (test true).Var → Bin X), PatternAnswer (table true).reduce p := by
  rw [(table true).reduce_iff (atom false)]
  refine ⟨fun _ => atom true, ?_⟩
  intro i
  rw [eval_rhs]
  cases i
  · have h : (test true).member false 1 := ⟨rfl,rfl,rfl⟩
    exact .symm (.hyp 1 h)
  · exact .refl _

/- Two stages in the same group: stage 0 (goal false) has no hypotheses, and
   stage 1 (goal true) has atom false = atom true as hypothesis 1. Stage 1's
   patched left-hypothesis slot is unavailable to stage 0: it agrees with .a
   in mode 0, disagrees in mode 1, and under wrapper W₁ (mode 0 → 1) disagrees
   already in mode 0. -/
def staged : Problem alphabet Unit where
  left _ := atom false
  right _ := atom true
  member i k := k = 1 ∧ i = true
  range := by
    rintro _ _ ⟨rfl, _⟩
    exact ⟨by decide, by decide⟩
  lhs _ := .hole ()
  rhs _ := atom false
  group _ := false
  stage i := if i then 1 else 0
  chain := by
    intro j i _ le k mem
    rcases mem with ⟨rfl, rfl⟩
    cases i
    · simp at le
    · exact ⟨rfl, rfl⟩
  binary _ := rfl

def laterSlot : staged.Slot := ⟨true, .hyp 1 ⟨rfl, rfl⟩ false, true⟩

theorem laterSlot_unavailable : ¬ staged.Available false laterSlot.owner := by
  rintro ⟨_, le⟩
  simp [staged, laterSlot] at le

private theorem staged_rigid {s t : Ground alphabet} (h : staged.Converts false s t) : s = t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | hyp _ mem => exact Bool.false_ne_true mem.2 |>.elim
  | node g _ ih => exact congrArg (Pattern.node g) (funext ih)

noncomputable def stagedCounter : Algebra (Bool ⊕ Bool) (staged.Class false × Nat) :=
  letI : DecidableEq (staged.Class false) := Classical.typeDecidableEq _
  staged.counter (staged.classes (atom false) false) false (fun _ => .a)

theorem laterSlot_mode0 (tag payload : Raw) :
    decode alphabet stagedCounter (laterSlot.other (fun _ => .a) tag payload) 0 =
      decode alphabet stagedCounter (.a : Raw) 0 := by
  rw [decode_atom]
  unfold Problem.Slot.other
  simp only [laterSlot, if_true]
  rw [decode_patch alphabet _ _ _ _ (JCA.BinaryMarker.marked_opaque ..)]
  exact wrong_mode alphabet _ laterSlot.edge.lt _ 0 (by decide)

theorem laterSlot_mode1_ne (tag payload : Raw) :
    decode alphabet stagedCounter (laterSlot.other (fun _ => .a) tag payload) 1 ≠
      decode alphabet stagedCounter (.a : Raw) 1 := by
  intro eq
  letI : DecidableEq (staged.Class false) := Classical.typeDecidableEq _
  have h : decode alphabet stagedCounter (laterSlot.other (fun _ => .a) tag payload) 1 =
      decode alphabet stagedCounter (.a : Raw) 1 := eq
  rw [decode_atom] at h
  unfold Problem.Slot.other at h
  simp only [laterSlot, if_true] at h
  rw [decode_patch alphabet _ _ _ _ (JCA.BinaryMarker.marked_opaque ..)] at h
  change decode alphabet stagedCounter
      ((Problem.Use.hyp (R := staged) (i := true) 1 ⟨rfl, rfl⟩ false).template (fun _ => .a)) 1 =
    stagedCounter.fallback 1 at h
  rw [Problem.hyp_template] at h
  simp only [Bool.false_eq_true, if_false, stagedCounter, Problem.counter] at h
  rw [decode_cut alphabet _ (by decide : 1 ≤ alphabet.m), Model.ground_value] at h
  have fst := congrArg Prod.fst h
  change fold alphabet (staged.classes (atom false) false).ops Empty.elim (atom false) =
    (staged.classes (atom false) false).fallback 1 at fst
  rw [Problem.quotient_ground] at fst
  change staged.cls false (atom false) = staged.cls false (atom true) at fst
  exact Bool.false_ne_true (Pattern.node.inj (staged_rigid (Quotient.exact fst))).1

def wrapperBody : Bin Unit := BinaryJCA.OneConstant.makeMacro 0 [.hole ()]

theorem laterSlot_wrapped_mode0_ne (tag payload : Raw) :
    decode alphabet stagedCounter
        (wrapperBody.sub fun _ => laterSlot.other (fun _ => .a) tag payload) 0 ≠
      decode alphabet stagedCounter (wrapperBody.sub fun _ => (.a : Raw)) 0 := by
  have sub_wrap (t : Raw) : wrapperBody.sub (fun _ => t) =
      BinaryJCA.OneConstant.makeMacro 0 [t] := rfl
  rw [sub_wrap, sub_wrap,
    decode_wrapper alphabet _ (by decide : 0 < alphabet.m),
    decode_wrapper alphabet _ (by decide : 0 < alphabet.m)]
  exact laterSlot_mode1_ne tag payload

end JCA.Binary.Control
