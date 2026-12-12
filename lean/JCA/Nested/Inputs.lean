import JCA.Certificate.Common

namespace JCA.Nested
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {U : Fin n → Prop}
    {D E : Constraint rank (Fin n)} {ps : List (Pivot rank (Fin n))}

abbrev Env (rank : S → Nat) (n : Nat) := Fin n → Tree rank
abbrev Sub (rank : S → Nat) (n : Nat) := Fin n → Pattern rank (Fin n)

def Agree (U : Fin n → Prop) (g t : Env rank n) := ∀ x, U x → g x = t x
def Fixes (U : Fin n → Prop) (σ : Sub rank n) := ∀ x, U x → σ x = .hole x
def applyTo (σ : Sub rank n) (g : Env rank n) := fun x => (σ x).eval g

theorem Fixes.agree {σ : Sub rank n} (h : Fixes U σ) (g : Env rank n) : Agree U g (applyTo σ g) :=
  fun x ux => by simp [applyTo,h x ux,eval]

def Only (U : Fin n → Prop) (σ : Sub rank n) :=
  (∀ x, ¬ U x → σ x = .hole x) ∧
  (∀ x, U x → ∀ y, occurs y (σ x) → U y)

theorem only_bind {a : Pivot rank (Fin n)} (pure : InputOnly U D) (mem : a.InSystem D) :
    Only U a.bind := by
  obtain ⟨e,he,w⟩ := mem
  have ux := pure e he _ (Walk.origin w _ (.inl rfl))
  constructor
  · intro x nx
    exact if_neg (show x ≠ a.var from fun eq => nx (eq.symm ▸ ux))
  · intro x u y occ
    unfold Pivot.bind at occ
    split at occ
    · exact pure e he _ (Walk.origin w _ (.inr occ))
    · cases (show y = x from occ); exact u

theorem only_next {σ : Sub rank n} (pure : InputOnly U D) (only : Only U σ) :
    InputOnly U (D.map (Eqn.map σ)) := by
  intro b mem y occ
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
  rcases occ with left | right
  · obtain ⟨x,hx,hy⟩ := (occurs_sub e.lhs σ y).mp left
    exact only.2 x (pure e me x (.inl hx)) _ hy
  · obtain ⟨x,hx,hy⟩ := (occurs_sub e.rhs σ y).mp right
    exact only.2 x (pure e me x (.inr hx)) _ hy

theorem only_inputs (pure : InputOnly U D) (run : Run D ps) : Only U (compose ps) := by
  induction run with
  | done =>
    refine ⟨fun _ _ => rfl,?_⟩
    intro x ux y occ
    cases (show y = x from occ)
    exact ux
  | @step D a ps mem _ ih =>
    have head := only_bind pure mem
    have tail := ih (only_next pure head)
    constructor
    · intro x nx
      simp only [compose,head.1 x nx,sub,tail.1 x nx]
    · intro x ux y occ
      obtain ⟨t,hx,hy⟩ := (occurs_sub (a.bind x) (compose ps) y).mp occ
      exact tail.2 t (head.2 _ ux _ hx) _ hy

/-- Every premise solution has some extension to the output coordinates. -/
def Total (U : Fin n → Prop) (D E : Constraint rank (Fin n)) :=
  ∀ g, Holds D g → ∃ t, Agree U g t ∧ Holds E t

/-- A substitution which leaves inputs untouched, solves the output
    equations on D, and fixes every solution there. -/
structure Template (U : Fin n → Prop) (D E : Constraint rank (Fin n)) (σ : Sub rank n) : Prop where
  inputs : Fixes U σ
  solves : ∀ g, Holds D g → Holds E (applyTo σ g)
  fixes : ∀ g, Holds D g → Holds E g → applyTo σ g = g

theorem compatible {δ : Sub rank n} (only : Only U δ) (mgu : MGU D δ)
    {g t : Env rank n} (agree : Agree U g t) (sat : Holds D g) :
    applyTo δ t = t := by
  funext x
  by_cases ux : U x
  · have eq := congr_eval (θ := g) (φ := t) (δ x) (fun p hp => agree p (only.2 x ux p hp))
    exact eq.symm.trans ((congrFun (mgu.ground sat) x).trans (agree x ux))
  · simp [applyTo,only.1 x ux,eval]

end JCA.Nested

namespace JCA.Nested
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {U : Fin n → Prop}
    {D E : Constraint rank (Fin n)} {δ : Sub rank n}

theorem total_after (mgu : MGU D δ) (only : Only U δ) (h : Total U D E) :
    Total U [] (E.map (Eqn.map δ)) := by
  classical
  intro g _
  obtain ⟨t,agree,sol⟩ := h _ (mgu.unifies.instances g)
  let ρ := fun i => if U i then g i else t i
  refine ⟨ρ,fun i u => (if_pos u).symm,(holds_map _ _ _).mpr ?_⟩
  have eq : (fun i => (δ i).eval ρ) = t := by
    funext i
    by_cases hi : U i
    · have unchanged := congr_eval (θ := ρ) (φ := g) (δ i)
        (fun j hj => if_pos (only.2 i hi j hj))
      exact unchanged.trans (agree _ hi)
    · simp only [only.1 i hi,eval,ρ,if_neg hi]
  rwa [eq]

theorem lift_template {σ : Sub rank n} (mgu : MGU D δ) (only : Only U δ)
    (s : Template U [] (E.map (Eqn.map δ)) σ) : Template U D E σ := by
  refine ⟨s.inputs,?_,?_⟩
  · intro g sat
    have h := (holds_map ..).mp (s.solves g (by simp [Holds]))
    change Holds E (applyTo δ (applyTo σ g)) at h
    rwa [compatible only mgu (s.inputs.agree g) sat] at h
  · intro g sat done
    apply s.fixes g (by simp [Holds])
    rwa [holds_map,mgu.ground sat]

end JCA.Nested
