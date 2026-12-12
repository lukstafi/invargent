import JCA.Decision.Compare
import JCA.Unification

namespace JCA.Decision
open Pattern

variable {S X : Type} {rank : S → Nat} {D C : Constraint rank X}

section Substitution
variable [DecidableEq X]

def replace (a : Pivot rank X) (x : X) : Pattern rank X :=
  if x = a.var then a.term else hole x

def applySteps : List (Pivot rank X) → X → Pattern rank X
  | [] => hole
  | a :: ps => fun x => (replace a x).sub (applySteps ps)

theorem replace_eq (a : Pivot rank X) : replace a = a.bind := by
  funext x
  by_cases h : x = a.var <;> simp [replace,Pivot.bind,h]

theorem applySteps_eq (ps : List (Pivot rank X)) : applySteps ps = compose ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih => rw [applySteps,replace_eq,ih,compose]

end Substitution

variable [DecidableEq S] [DecidableEq X]

/-- One unit of fuel pays for one eliminated variable. A final scan
    for identity costs no fuel. -/
def steps : Nat → Constraint rank X → Option (List (Pivot rank X))
  | 0, E =>
    match scan E with
    | .same => some []
    | _ => none
  | k+1, E =>
    match scan E with
    | .same => some []
    | .clash => none
    | .bind a =>
      if a.var ∈ a.term.vars then none
      else (steps k (E.map (Eqn.map (replace a)))).map (a :: ·)

theorem trace_sound {k : Nat} {ps : List (Pivot rank X)} (yes : steps k D = some ps) :
    Run D ps := by
  induction k generalizing D ps with
  | zero =>
    rw [steps] at yes
    cases e : scan D <;> rw [e] at yes <;> cases yes
    exact .done (scan_same e)
  | succ k ih =>
    rw [steps] at yes
    cases e : scan D <;> rw [e] at yes
    · cases yes
      exact .done (scan_same e)
    · contradiction
    · rename_i a
      change (if a.var ∈ a.term.vars then none else
        (steps k (D.map (Eqn.map (replace a)))).map (a :: ·)) = some ps at yes
      split at yes
      · contradiction
      · rw [replace_eq] at yes
        obtain ⟨qs,h,rfl⟩ := Option.map_eq_some'.mp yes
        exact .step (scan_bind e) (ih h)

theorem trace_complete {k : Nat} {η : X → Tree rank} (sat : Holds D η)
    {xs : List X} (cover : Covers D xs) (enough : xs.length ≤ k) :
    ∃ ps, steps k D = some ps := by
  induction k generalizing D xs with
  | zero =>
    rw [steps]
    cases e : scan D with
    | same => exact ⟨_,rfl⟩
    | clash => exact (scan_clash e η sat).elim
    | bind =>
      obtain ⟨ys,less,_⟩ := Pivot.reduces (scan_bind e) cover sat
      omega
  | succ k ih =>
    rw [steps]
    cases e : scan D with
    | same => exact ⟨_,rfl⟩
    | clash => exact (scan_clash e η sat).elim
    | bind a =>
      have found := scan_bind e
      have fresh : a.var ∉ a.term.vars := by
        obtain ⟨eq,mem,w⟩ := found
        exact fun h => Walk.absent w (sat eq mem) ((mem_vars ..).mp h)
      obtain ⟨ys,lt,small,_⟩ := Pivot.reduces found cover sat
      obtain ⟨qs,t⟩ := ih (Pivot.next found sat) small (by omega)
      exact ⟨a :: qs,by simp only [if_neg fresh,replace_eq,t]; rfl⟩

/-- A tree unifier with no input valuation or proof argument. -/
def unify (D : Constraint rank X) : Option (X → Pattern rank X) :=
  (steps (variables D).length D).map applySteps

theorem unify_mgu {μ : X → Pattern rank X} (ok : unify D = some μ) : MGU D μ := by
  obtain ⟨ps,h,rfl⟩ := Option.map_eq_some'.mp ok
  rw [applySteps_eq]
  exact (trace_sound h).mgu

theorem unify_iff (base : Tree rank) (D : Constraint rank X) :
    (unify D).isSome = true ↔ ∃ η, Holds D η := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨μ,h⟩
    exact ⟨_,(unify_mgu h).unifies.instances fun _ => base⟩
  · rintro ⟨_,sat⟩
    obtain ⟨ps,h⟩ := trace_complete sat (covered D) (Nat.le_refl _)
    exact ⟨applySteps ps,by simp [unify,h]⟩

def identities (C : Constraint rank X) (μ : X → Pattern rank X) : Bool :=
  match scan (C.map (Eqn.map μ)) with
  | .same => true
  | _ => false

theorem identities_iff (C : Constraint rank X) (μ : X → Pattern rank X) :
    identities C μ = true ↔ Unifies C μ := by
  have h : scan (C.map (Eqn.map μ)) = .same ↔ Unifies C μ := by
    simp only [scan_iff,List.forall_mem_map,Eqn.map,Unifies]
  rw [← h]
  unfold identities
  cases scan (C.map (Eqn.map μ)) <;> simp

/-- The premise must have a unifier. Every conclusion must become
    an identity under the very same computed substitution. -/
def check (D C : Constraint rank X) : Bool :=
  match unify D with
  | none => false
  | some μ => identities C μ

theorem check_correct (A : Alphabet rank) (D C : Constraint rank X) :
    check D C = true ↔ (∃ η, Holds D η) ∧ ∀ η, Holds D η → Holds C η := by
  rw [← unify_iff A.base]
  unfold check
  cases h : unify D with
  | none => simp
  | some μ => simp [identities_iff,(unify_mgu h).entails A]

end JCA.Decision
