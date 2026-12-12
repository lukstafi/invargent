import JCA.RigidBits.Congruence

/- A saturated ground table recognizes exactly the congruence classes
   of its subterms. Above the outside value, forks remain free. -/
namespace JCA.OneRigidVar
open Chains RigidBits.Congruence

variable {C : Type} [DecidableEq C] (H : List (Hyp C)) (E : List (Data C))

theorem lookup {f : Form H E} {k : State H E} (h : applyForm H E f = some k) :
    ∃ z, ∃ m : z ∈ support H E,
      form H E (classes H E) z = f ∧ idOf H E z m = k := by
  unfold applyForm at h
  obtain ⟨z,found,rfl⟩ := Option.map_eq_some.mp h
  have eq := List.find?_some found
  exact ⟨z.val,z.property,of_decide_eq_true eq,rfl⟩

theorem branch {l r : Data C} {k : State H E} (h : eval H E (.fork l r) = some k) :
    ∃ a b, ∃ m : Data.fork a b ∈ support H E,
      eval H E a = eval H E l ∧ eval H E b = eval H E r ∧ idOf H E (.fork a b) m = k := by
  rw [eval] at h
  obtain ⟨z,m,eq,hk⟩ := lookup H E h
  cases z with
  | leaf => contradiction
  | fork a b =>
    obtain ⟨ma,mb⟩ := closed H E a b m
    refine ⟨a,b,m,?_,?_,hk⟩
    · rw [eval_id H E a ma]
      have e := (Prod.mk.inj (Sum.inr.inj eq)).1
      rwa [find,dif_pos ma] at e
    · rw [eval_id H E b mb]
      have e := (Prod.mk.inj (Sum.inr.inj eq)).2
      rwa [find,dif_pos mb] at e

theorem origin {t : Data C} {k : State H E} (h : eval H E t = some k) :
    ∃ z, ∃ m : z ∈ support H E, idOf H E z m = k := by
  cases t <;> rw [eval] at h <;> obtain ⟨z,m,_,eq⟩ := lookup H E h <;> exact ⟨z,m,eq⟩

/-- Each ordinary state stands for one class, even on unseen inputs. -/
theorem realized {t z : Data C} (m : z ∈ support H E)
    (h : eval H E t = some (idOf H E z m)) : Equates H t z := by
  induction t generalizing z with
  | leaf c =>
    rw [eval] at h
    obtain ⟨u,mu,eq,hk⟩ := lookup H E h
    cases u with
    | fork => contradiction
    | leaf d =>
      have e : d = c := Sum.inl.inj eq
      subst d
      exact sound_id H E hk
  | fork l r ih jh =>
    obtain ⟨a,b,mab,ha,hb,hk⟩ := branch H E h
    obtain ⟨ma,mb⟩ := closed H E a b mab
    exact .trans (.fork (ih ma (ha.symm.trans (eval_id H E a ma)))
      (jh mb (hb.symm.trans (eval_id H E b mb)))) (sound_id H E hk)

theorem inside {x y : Data C} {k : State H E}
    (h : eval H E x = some k) (e : eval H E y = some k) : Equates H x y := by
  obtain ⟨z,m,eq⟩ := origin H E h
  subst k
  exact .trans (realized H E m h) (.symm (realized H E m e))

theorem outside_iff (t : Data C) :
    eval H E t = none ↔ ∀ z ∈ support H E, ¬Equates H t z := by
  constructor
  · intro h z m eq
    have k := respects H E eq
    rw [h,eval_id H E z m] at k
    contradiction
  intro h
  cases eq : eval H E t with
  | none => rfl
  | some k =>
    obtain ⟨z,m,e⟩ := origin H E eq
    exact (h z m (realized H E m (eq.trans (congrArg some e.symm)))).elim

theorem outside_fork {l r : Data C}
    (h : eval H E l = none ∨ eval H E r = none) : eval H E (.fork l r) = none := by
  cases e : eval H E (.fork l r) with
  | none => rfl
  | some k =>
    obtain ⟨a,b,m,ea,eb,_⟩ := branch H E e
    obtain ⟨ma,mb⟩ := closed H E a b m
    rw [← ea,← eb,eval_id H E a ma,eval_id H E b mb] at h
    rcases h with h|h <;> contradiction

/-- Inspect the root once. Only the two children may use arbitrary
    equations from the presentation. -/
inductive Root : Data C → Data C → Prop where
  | leaf (c) : Root (.leaf c) (.leaf c)
  | fork {a b c d} : Equates H a c → Equates H b d → Root (.fork a b) (.fork c d)

/-- Outside the tabulated classes no hypothesis can change the root. -/
theorem root {t u : Data C} (e : Equates H t u) (h : eval H E t = none) : Root H t u := by
  induction e with
  | refl t =>
    cases t with
    | leaf => exact .leaf _
    | fork => exact .fork (.refl _) (.refl _)
  | symm eq ih =>
    cases ih ((respects H E eq).trans h) with
    | leaf => exact .leaf _
    | fork a b => exact .fork (.symm a) (.symm b)
  | trans eq _ ih jh =>
    have l := ih h
    have r := jh ((respects H E eq).symm.trans h)
    cases l with
    | leaf => cases r; exact .leaf _
    | fork a b =>
      cases r with
      | fork c d => exact .fork (.trans a c) (.trans b d)
  | hyp p m =>
    rw [eval_id H E _ (given H E p m).1] at h
    contradiction
  | fork a b => exact .fork a b

/-- Number of free binary constructors above all tabulated subtrees.
    Every context containing an outside input strictly increases this
    number unless the context is the variable itself. -/
def weight : Data C → Nat
  | .leaf _ => 0
  | .fork l r =>
    if eval H E (.fork l r) = none then weight l + weight r + 1 else 0

theorem light {t : Data C} (h : t ∈ support H E) : weight H E t = 0 := by
  cases t with
  | leaf => rfl
  | fork l r => simp [weight,eval_id H E _ h]

theorem weight_eq {t u : Data C} (e : Equates H t u) : weight H E t = weight H E u := by
  induction e with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | hyp p m => rw [light H E (given H E p m).1,light H E (given H E p m).2]
  | fork a b ih jh => rw [weight,weight,respects H E (.fork a b),ih,jh]

end JCA.OneRigidVar
