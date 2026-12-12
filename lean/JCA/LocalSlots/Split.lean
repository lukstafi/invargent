import JCA.Restricted.Profile

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

/-- A single component of a column test may itself be nonlinear. -/
def Matches (p : Pattern r H) (t : Tree r) := ∃ θ, t = p.eval θ

def Apart (p : X → Pattern r H) :=
  ∀ x y z, occurs z (p x) → occurs z (p y) → x = y

theorem apart_sub {p : X → Pattern r H} {u : H → Pattern r Z}
    (hp : Apart p) (hu : Apart u) : Apart (fun x => (p x).sub u) := by
  intro x y z fx fy
  obtain ⟨a,l,e⟩ := (occurs_sub ..).mp fx
  obtain ⟨b,t,f⟩ := (occurs_sub ..).mp fy
  obtain rfl := hu a b z e f
  exact hp x y a l t

theorem apart_lift {T : Type} {k : T → Nat} (F : Frames r k)
    {p : X → Pattern r H} (h : Apart p) : Apart (fun x => F.term (p x)) :=
  fun x y z u v => h x y z (F.occurs_of_term u) (F.occurs_of_term v)

theorem split (a : Tree r) {p : X → Pattern r H} (sep : Apart p)
    (g : X → Tree r) : inst p g ↔ ∀ x, Matches (p x) (g x) := by
  classical
  constructor
  · exact fun ⟨θ,e⟩ x => ⟨θ,e x⟩
  · intro each
    let f (y : H) : Tree r :=
      if e : ∃ x, occurs y (p x) then (each e.choose).choose y else a
    refine ⟨f,fun x => (each x).choose_spec.trans (congr_eval _ ?_)⟩
    intro y hy
    rw [show f y = _ from dif_pos (show ∃ x, occurs y (p x) from ⟨x,hy⟩)]
    have eq (h : ∃ x, occurs y (p x)) : x = h.choose := sep x _ _ hy h.choose_spec
    exact congrArg (fun v => (each v).choose y) (eq _)

variable (P : Program r X) (M : Program r Y)

def combined (i : Bool) (x : X) : Pattern r (P.γ i) := (P.K i x).sub (P.U i)

def Before (i : Bool) (x : X) := M.extend.term (P.K i x)
def After (i : Bool) (x : X) := M.extend.term (combined P i x)

/-- The declarations are interpreted over M's expanded type signature.
    Only the two local pattern tests depend on P. -/
def Local (q : X → M.Term H) := ∀ i,
  (∃ θ, ∀ x, Matches (Before P M i x) ((q x).eval θ)) ∧
   ∀ θ, (∀ x, Matches (Before P M i x) ((q x).eval θ)) →
     ∀ x, Matches (After P M i x) ((q x).eval θ)

theorem open_iff (h : Restricted.NoCross P) (i : Bool) (g : X → M.Ty) :
    (∀ x, Matches (Before P M i x) (g x)) ↔ inst (Before P M i) g :=
  (split M.R (apart_lift M.extend (h i).1) _).symm

theorem after_iff (h : Restricted.NoCross P) (i : Bool) (g : X → M.Ty) :
    (∀ x, Matches (After P M i x) (g x)) ↔ inst (After P M i) g :=
  (split M.R (apart_lift M.extend (apart_sub (h i).1 (h i).2)) _).symm

theorem after_eval (i : Bool) (x : X) (c : P.γ i → M.Ty) :
    (After P M i x).eval c =
      (Before P M i x).eval (fun y => (M.extend.term (P.U i y)).eval c) := by
  rw [After,combined,← Frames.sub_term,eval_sub,Before]

end JCA.LocalSlots
