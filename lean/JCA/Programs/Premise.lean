import JCA.Programs.Fresh

namespace JCA.Programs.Fixed.Pair
open Binary.Signature Pattern

variable {V H : Type} (p : Pair V) (xs : Roster V) (t : T)

def Original (Q : V → Term H) :=
  Answers (fun i => [p.pre i]) (fun i => [p.post t i]) (inst Q)

theorem extend {Q : V → Term H} (h : p.Original t Q) :
    p.Shifted xs t (extra Q) := by
  intro i
  constructor
  · obtain ⟨g,e,pre⟩ := (h i).1
    refine ⟨_,lifted e (p.fill xs t i g),(p.test_iff xs t i _).mpr ⟨pre,rfl⟩⟩
  · intro g e pre
    obtain ⟨guard,fixed⟩ := (p.test_iff xs t i g).mp pre
    exact (p.requires_iff xs t i g fixed).mpr ((h i).2 _ (forget_extra e) guard)

theorem recover {Q : Option V → Term H} (h : p.Shifted xs t Q) :
    p.Original t (fun x => Q (some x)) := by
  intro i
  constructor
  · obtain ⟨g,e,pre⟩ := (h i).1
    exact ⟨_,dropped e,((p.test_iff xs t i g).mp pre).1⟩
  · intro g e pre
    let v := liftG g (p.fill xs t i g)
    have f : inst Q v := p.free xs t h e _
    have step := (h i).2 v f ((p.test_iff xs t i v).mpr ⟨pre,rfl⟩)
    exact (p.requires_iff xs t i v rfl).mp step

theorem product {Q : Option V → Term H} (h : p.Shifted xs t Q) (g : Option V → T) :
    inst Q g ↔ inst (fun x => Q (some x)) (forget g) := by
  refine ⟨dropped,?_⟩
  intro ok
  have eq : liftG (forget g) (g none) = g := by funext x; cases x <;> rfl
  exact eq ▸ p.free xs t h ok (g none)

theorem extra_iff (Q : V → Term H) (g : Option V → T) :
    inst (extra Q) g ↔ inst Q (forget g) := by
  refine ⟨forget_extra,?_⟩
  intro ok
  have eq : liftG (forget g) (g none) = g := by funext x; cases x <;> rfl
  exact eq ▸ lifted ok (g none)

/-- For any family of pairs, move the varying term from a conclusion
    into a premise, with one new variable. Both directions preserve the
    complete relation of instances on the old variables. -/
theorem shifted : (p.shift xs).tests t ↔ p.accepts t := by
  have cover : ∀ y : Option V, y ∈ none :: xs.items.map some := by
    rintro (_|x)
    · exact .head _
    · exact .tail _ (List.mem_map.mpr ⟨x,xs.complete x,rfl⟩)
  rw [tests,accepts,answers_are_patterns false cover,answers_are_patterns false xs.complete]
  constructor
  · rintro ⟨_,_,h⟩
    exact ⟨_,_,p.recover xs t h⟩
  · rintro ⟨_,_,h⟩
    exact ⟨_,_,p.extend xs t h⟩

end JCA.Programs.Fixed.Pair

namespace JCA.Programs.Fixed.Pin
open Chains (System Data)
variable {I C X : Type} [DecidableEq I] [DecidableEq C] (M : System I C X) (x : X)

def moved [DecidableEq X] := (pair M x).shift (variables (E M x))

/-- FSCD cor:fixed with the blank in a premise. As in the conclusion
    version, the source is a fixed system with one designated variable. -/
theorem premise [DecidableEq X] (w : Data C) :
    (moved M x).tests (Binary.Signature.ground (word M w)) ↔ ∃ d, M.Solves d ∧ d x = w :=
  ((pair M x).shifted _ _).trans (fixed M x w)

end JCA.Programs.Fixed.Pin
