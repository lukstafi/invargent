import JCA.Tiling.Rows

namespace JCA.Tiling.Net
open TwoObservations TwoObservations.Tree

variable {S T E C A B : Type} {N : Net S T E C A B} {F : N.Facts}

def Output.stored (o : N.Output N.Input) (k : Id N) :=
  observe (N.view k.side) (o.check k false)

theorem Tests.typed {o : N.Output N.Input} (ok : N.Tests F o) (k : Id N) :
    Typed (N.color k) (N.depth k) (o.stored k) := by
  apply shape k (o.check k)
  · intro j
    have h := (ok (!k.side)).check k j
    simpa only [Bool.not_eq_self,if_false,Output.sub,finalReg,view] using h
  · exact (show observe _ _ = _ from by
      simpa only [if_true,Output.sub] using ((ok k.side).check k true).symm)

theorem Tests.maps {o : N.Output N.Input} (ok : N.Tests F o) (e : E) :
    observe (N.applyMap e) (o.stored (.source (N.source e))) =
      o.stored (.target (N.target e)) := by
  apply genuine e _ (o.transfer e) o.stored ok.typed rfl
  · intro b; exact (ok false).transfer e b
  · intro b; cases b <;> exact (ok true).transfer e _

/-- A family of typed right arrays. The structural equations compare
    target arrays. The only substitutions are the network's leaf maps. -/
structure Arrays (N : Net S T E C A B) (F : N.Facts) where
  src : S → Tree N.Input
  tgt : T → Tree N.Input
  srcTyped : ∀ s, Typed (N.color (.source s)) (N.sourceDepth s) (src s)
  tgtTyped : ∀ t, Typed (N.color (.target t)) (N.targetDepth t) (tgt t)
  maps : ∀ e, observe (N.applyMap e) (src (N.source e)) = tgt (N.target e)
  facts : N.Holds F (N.view true) tgt

def Tests.arrays {o : N.Output N.Input} (ok : N.Tests F o) : N.Arrays F where
  src s := o.stored (.source s)
  tgt t := o.stored (.target t)
  srcTyped s := ok.typed (.source s)
  tgtTyped t := ok.typed (.target t)
  maps := ok.maps
  facts := (ok true).structureEq rfl

def privateColor (N : Net S T E C A B) (e : E) : N.Input → Tree N.Input
  | .raw (.source _ a) => .label (.raw (.privateCopy e a))
  | _ => .atom

theorem private_typed (e : E) {d : Nat} {t : Tree N.Input}
    (h : Typed (N.color (.source (N.source e))) d t) :
    Typed (N.color (.privateCopy e)) d (observe (N.privateColor e) t) := by
  induction h with
  | leaf ok =>
    rename_i c
    cases c with
    | raw x =>
      cases x with
      | source s a => exact .leaf ⟨rfl,ok.2⟩
      | _ => exact ok.elim
    | _ => exact ok.elim
  | node _ _ ih jh => exact .node ih jh

theorem check_body (k : Id N) (j : Bool) {d : Nat} {t : Tree N.Input}
    (h : Typed (N.color k) d t) :
    ∃ p, observe (N.view k.side) p = t ∧
      observe (N.view (!k.side)) p = perfect (N.marker k j) d := by
  induction h with
  | leaf ok =>
    rename_i c
    cases c with
    | raw x =>
      exact ⟨.label (.check k j x ok), by simp [observe,view], by simp [observe,view,perfect]⟩
    | _ => exact ok.elim
  | node _ _ ih jh =>
    obtain ⟨l,a,b⟩ := ih
    obtain ⟨r,c,d⟩ := jh
    exact ⟨.fork l r,by simp [observe,a,c],by simp [observe,b,d,perfect]⟩

theorem transfer_body (e : E) (b : Bool) {d : Nat} {t : Tree N.Input}
    (h : Typed (N.color (.source (N.source e))) d t) :
    ∃ p, observe (N.view false) p = observe (N.privateColor e) t ∧
      observe (N.view true) p = if b then observe (N.applyMap e) t else t := by
  induction h with
  | leaf ok =>
    rename_i c
    cases c with
    | raw x =>
      cases x with
      | source s a =>
        have eq : N.source e = s := ok.1
        subst s
        exact ⟨.label (.transfer e a ok.2 b), rfl, rfl⟩
      | _ => exact ok.elim
    | _ => exact ok.elim
  | node _ _ ih jh =>
    obtain ⟨l,a,x⟩ := ih
    obtain ⟨r,c,y⟩ := jh
    exact ⟨.fork l r,by simp [observe,a,c],by cases b <;> simp_all [observe]⟩

namespace Arrays
variable (W : N.Arrays F)

def all : Id N → Tree N.Input
  | .source s => W.src s
  | .target t => W.tgt t
  | .privateCopy e => observe (N.privateColor e) (W.src (N.source e))

theorem typed (k : Id N) : Typed (N.color k) (N.depth k) (W.all k) := by
  cases k with
  | source s => exact W.srcTyped s
  | target t => exact W.tgtTyped t
  | privateCopy e => exact private_typed e (W.srcTyped _)

noncomputable def output : N.Output N.Input where
  check k j := (check_body k j (W.typed k)).choose
  transfer e b := (transfer_body e b (W.srcTyped (N.source e))).choose

theorem checked (k : Id N) (j : Bool) :
    observe (N.view k.side) (W.output.check k j) = W.all k :=
  (check_body k j (W.typed k)).choose_spec.1

theorem tests : N.Tests F W.output := by
  intro row
  constructor
  · intro k j
    by_cases eq : row = k.side
    · subst row; simp [Output.sub,W.checked]
    · have opposite : row = !k.side := by
        cases row <;> cases a : k.side <;> simp_all
      rw [if_neg eq,finalReg,view,if_neg eq,opposite]
      exact (check_body k j (W.typed k)).choose_spec.2
  · intro e b
    have w := (transfer_body e b (W.srcTyped (N.source e))).choose_spec
    cases row with
    | false =>
      exact w.1.trans (W.checked (.privateCopy e) false).symm
    | true =>
      have seen : observe (N.view true) (W.output.check (N.dest e b) false) =
          W.all (N.dest e b) := by
        cases b
        · exact W.checked (N.dest e false) false
        · exact W.checked (N.dest e true) false
      change observe _ _ = observe (N.view true) _
      rw [seen]
      cases b <;> simpa [output,dest,all,W.maps] using w.2
  · intro eq
    subst row
    have same : (W.output.sub (N.view true)).targets = W.tgt := by
      funext t
      exact W.checked (.target t) false
    rw [same]
    exact W.facts

end Arrays

theorem reduction (N : Net S T E C A B) (F : N.Facts) :
    (∃ o, N.Relevant F o) ↔ Nonempty (N.Arrays F) := by
  constructor
  · rintro ⟨o,h⟩
    exact ⟨((N.relevant_iff F o).mp h).arrays⟩
  · rintro ⟨W⟩
    exact ⟨W.output,(N.relevant_iff F _).mpr W.tests⟩

end JCA.Tiling.Net
