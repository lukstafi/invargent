import JCA.Unification

/- A fixed tuple of free terms denotes its set of ground instances.
   Inclusion is one-sided matching, even if the smaller pattern has
   repeated variables at different depths and in different coordinates. -/
namespace JCA.Thesis.Tuples
open JCA.Pattern
variable {S X Y I : Type} {rank : S → Nat}

abbrev Tuple (rank : S → Nat) (I X : Type) := I → Pattern rank X

def Instance (p : Tuple rank I X) (r : I → Tree rank) :=
  ∃ θ, ∀ i, r i = (p i).eval θ

def Covers (p : Tuple rank I X) (q : Tuple rank I Y) :=
  ∀ r, Instance q r → Instance p r

def Strict (p : Tuple rank I X) (q : Tuple rank I Y) :=
  Covers p q ∧ ¬ Covers q p

def Real (σ : (Y → Tree rank) → X → Tree rank) (x : X) (t : Pattern rank Y) :=
  ∀ ρ, σ ρ x = t.eval ρ

theorem extract (A : Alphabet rank) {p : Pattern rank X} {q : Pattern rank Y}
    {σ : (Y → Tree rank) → X → Tree rank}
    (agree : ∀ ρ, p.eval (σ ρ) = q.eval ρ) {x : X} (occ : p.occurs x) :
    ∃ t, Real σ x t := by
  induction p generalizing q with
  | hole y =>
    cases (show x = y from occ)
    exact ⟨q,agree⟩
  | node g args ih =>
    obtain ⟨i,atChild⟩ := occ
    cases q with
    | hole y =>
      obtain ⟨t,avoid⟩ := A.avoid g
      exact (avoid _ (agree (fun _ => t)).symm).elim
    | node h children =>
      have eq := (Tree.node.inj (agree (fun _ => A.base))).1
      subst h
      exact ih i (q := children i)
        (fun ρ => congrFun (eq_of_heq (Tree.node.inj (agree ρ)).2) i) atChild

theorem matching (A : Alphabet rank) {p : Tuple rank I X} {q : Tuple rank I Y} :
    Covers p q ↔ ∃ τ : X → Pattern rank Y, ∀ i, (p i).sub τ = q i := by
  classical
  constructor
  · intro covers
    have h (ρ : Y → Tree rank) := covers (fun i => (q i).eval ρ) ⟨ρ,fun _ => rfl⟩
    let σ := fun ρ => (h ρ).choose
    let τ := fun x => if e : ∃ t, Real σ x t then e.choose else Pattern.lift A.base
    refine ⟨τ,?_⟩
    intro i
    apply Pattern.separate A
    intro ρ
    rw [eval_sub]
    refine Eq.trans ?_ ((h ρ).choose_spec i).symm
    apply Pattern.congr_eval
    intro x occ
    have e := extract A (q := q i) (σ := σ)
      (fun φ => ((h φ).choose_spec i).symm) occ
    rw [show τ x = e.choose by simp only [τ,dif_pos e]]
    exact (e.choose_spec ρ).symm
  · rintro ⟨τ,h⟩ r ⟨ρ,inst⟩
    refine ⟨fun x => (τ x).eval ρ,?_⟩
    intro i
    rw [inst i,← h i,eval_sub]

/-- A scheme may use arbitrarily many auxiliary variables. The observed
    coordinates may themselves be composite type expressions. -/
structure Scheme (rank : S → Nat) (I : Type) where
  X : Type
  equations : Constraint rank X
  tuple : Tuple rank I X

def Scheme.Admit (d : Scheme rank I) (r : I → Tree rank) :=
  ∃ θ, JCA.Holds d.equations θ ∧ ∀ i, r i = (d.tuple i).eval θ

theorem Scheme.pattern {d : Scheme rank I} {r : I → Tree rank} (h : d.Admit r) :
    ∃ p : Tuple rank I d.X, ∀ z, d.Admit z ↔ Instance p z := by
  obtain ⟨_,sat,_⟩ := h
  obtain ⟨μ,ok⟩ := JCA.mgu_of_holds sat
  refine ⟨fun i => (d.tuple i).sub μ,?_⟩
  intro z
  constructor
  · rintro ⟨θ,yes,inst⟩
    exact ⟨θ,fun i => by rw [eval_sub,ok.ground yes,inst]⟩
  · rintro ⟨θ,inst⟩
    exact ⟨_,ok.unifies.instances θ,fun i => by rw [inst,eval_sub]⟩

end JCA.Thesis.Tuples
