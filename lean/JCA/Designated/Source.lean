import JCA.Designated.Asks
import JCA.Repeated.Source

namespace JCA.Repeated.Rules
open JCA.Binary
open Designated.Tracks (Path system children)
open Pattern

variable {G X : Type} {L : Layout (G ⊕ Unit)} {k : Nat} (R : Rules L k)

def close (x : Ground L) : Tree (rank L) := x.eval Empty.elim

@[simp] theorem lift_close (x : Ground L) : lift (close x) = x := by
  induction x with
  | hole x => exact nomatch x
  | node g args ih =>
    unfold close; rw [eval,lift]
    exact congrArg _ (funext ih)

theorem close_fill (x : X → Ground L) (p : Source L X) :
    close (fill x p) = p.eval (fun i => close (x i)) := by
  induction p with
  | hole => rfl
  | node g args ih =>
    rw [fill,eval]
    exact congrArg (Tree.node g) (funext ih)

def directedRules := List.ofFn fun i => (close (R.left i),close (R.right i))

theorem to_path {s t : Ground L} (h : R.Reach s t) :
    Path (system R.directedRules) (close s) (close t) := by
  induction h with
  | refl => exact .same _
  | rule i => exact .rule (List.mem_ofFn.mpr ⟨i,rfl⟩)
  | trans _ _ a b => exact .trans a b
  | node g _ ih => exact children (g := g) ih

theorem of_path {s t : Tree (rank L)} (h : Path (system R.directedRules) s t) :
    R.Reach (lift s) (lift t) := by
  induction h with
  | rule e =>
    obtain ⟨i,eq⟩ := List.mem_ofFn.mp e
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    rw [← a,← b,lift_close,lift_close]
    exact .rule _
  | same => exact .refl _
  | trans _ _ a b => exact .trans a b
  | inside i same _ ih =>
    rw [lift,lift]
    apply Reach.node
    intro j
    by_cases e : j = i
    · subst j; exact ih
    · rw [same j e]; exact .refl _

theorem steps_path (s t : Ground L) :
    R.Steps s t ↔ Path (system R.directedRules) (close s) (close t) := by
  rw [← reach_iff]
  exact ⟨R.to_path,fun h => by simpa only [lift_close] using R.of_path h⟩

theorem path_iff (s t : Source L X) :
    (∃ d, R.Steps (fill d s) (fill d t)) ↔
      ∃ d, Path (system R.directedRules) (s.eval d) (t.eval d) := by
  simp only [steps_path,close_fill]
  constructor
  · exact fun ⟨_,h⟩ => ⟨_,h⟩
  · rintro ⟨d,h⟩
    exact ⟨fun i => lift (d i),by simpa only [close,eval_lift] using h⟩

end JCA.Repeated.Rules

namespace JCA.Repeated.Indexed.Source
open Designated.Tracks

/-- The rule list and the target pattern stay fixed while the input
    varies. All six holes share the same assignment on both sides. -/
theorem two_calls {X : Type} {accepts : X → Prop} (h : Indexed.Source accepts) :
    ∃ G : Type, ∃ r : G → Nat, ∃ root : Tree r, ∃ rules : List (Tree r × Tree r),
    ∃ _s : JCA.Binary.Cover G, ∃ start : X → Pattern r (Fin 6), ∃ goal : Pattern r (Fin 6),
    ∀ x, TwoCalls root (system rules) (start x) goal ↔ accepts x := by
  obtain ⟨G,L,k,R,start,goal,ok⟩ := h
  let s : JCA.Binary.Cover G := ⟨L.letters.filterMap (Sum.elim some (fun _ => none)),
    fun g => List.mem_filterMap.mpr ⟨.inl g,L.complete _,rfl⟩⟩
  refine ⟨G,_,Rules.close R.base,R.directedRules,s,start,goal,?_⟩
  intro x
  exact (Designated.Tracks.two_calls _ _ _ _ s.items _ s.complete (finCover 6).complete).trans
    ((R.path_iff (start x) goal).symm.trans (ok x))

end JCA.Repeated.Indexed.Source
