import JCA.Programs.Correspondence
import JCA.Maximal.Prune

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat} (P : Program r X)

def intro (i : Bool) (x : X) := P.extend.term (P.K i x)
def use (i : Bool) (y : P.β i) := P.extend.term (P.U i y)
def good (i : Bool) (x : X) := (intro P i x).sub (use P i)

theorem eval_good (i : Bool) (x : X) (c : P.γ i → P.Ty) :
    (good P i x).eval c = P.introIndices i (P.useIndices i c) x :=
  eval_sub ..

def Row (Q : X → P.Term H) (i : Bool) :=
  (∃ g, inst Q g ∧ inst (intro P i) g) ∧
    ∀ g, inst Q g → ∀ b, g = P.introIndices i b → inst (use P i) b

def Accept (Q : X → P.Term H) := ∀ i, Row P Q i

theorem typed (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    (Q : X → P.Term H) (t : P.Term H) :
    Core.LiveType P syms Γ inv (P.tag Q) t ↔ Accept P Q ∧
      ∀ θ i b, (fun x => (Q x).eval θ) = P.introIndices i b → t.eval θ = P.R := by
  simp only [Core.LiveType,Program.tag_eval,Core.typed_iff,Core.binds]
  constructor
  · rintro ⟨sound,live⟩
    refine ⟨?_,fun θ i b h => (sound θ i b h).1⟩
    intro i
    constructor
    · obtain ⟨θ,_,b,h,_⟩ := live i
      exact ⟨_,⟨θ,fun _ => rfl⟩,⟨b,congrFun h⟩⟩
    · rintro g ⟨θ,e⟩ b eq
      obtain ⟨c,h⟩ := (sound θ i b ((funext e).symm.trans eq)).2
      exact ⟨c,congrFun h.symm⟩
  · rintro ⟨ok,result⟩
    constructor
    · intro θ i b e
      obtain ⟨c,h⟩ := (ok i).2 _ ⟨θ,fun _ => rfl⟩ b e
      exact ⟨result _ _ _ e,c,(funext h).symm⟩
    · intro i
      obtain ⟨g,⟨θ,e⟩,b,h⟩ := (ok i).1
      exact ⟨θ,_,b,(funext e).symm.trans (funext h),rfl⟩

theorem accepts_iff (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    (Q : X → P.Term H) :
    Accept P Q ↔ Core.LiveType P syms Γ inv (P.tag Q) P.result := by
  rw [typed]
  simp

theorem exists_iff (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (∃ (H : Type) (Q : X → P.Term H), Accept P Q) ↔ Core.Inhabits P syms Γ inv := by
  constructor
  · rintro ⟨H,Q,h⟩
    exact ⟨H,_,(Core.live_iff _ _ _ _ _ _).mpr ((accepts_iff _ _ _ _ _).mp h)⟩
  · rintro ⟨H,p,sound,live⟩
    obtain ⟨s,t,rfl⟩ := Core.decompose _ _ sound
    have kind := (Core.live_iff _ _ _ _ _ _).mp ⟨sound,live⟩
    obtain ⟨Q,rfl⟩ := Core.domain _ _ kind
    exact ⟨H,Q,((typed _ _ _ _ _ _).mp kind).1⟩

theorem example_of_ok {Q : X → P.Term H} (h : Accept P Q) (i : Bool) :
    ∃ g, inst Q g ∧ inst (good P i) g := by
  obtain ⟨g,m,b,e⟩ := (h i).1
  obtain ⟨c,f⟩ := (h i).2 g m b (funext e)
  refine ⟨g,m,c,?_⟩
  intro x
  rw [eval_good,← show b = P.useIndices i c from funext f]
  exact e x

end JCA.Restricted
