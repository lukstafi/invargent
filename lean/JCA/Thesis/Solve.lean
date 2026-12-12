import JCA.Thesis.Scan

namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {E V : S → Type}

structure Solution (F : Signature S K) (E : S → Type) (X : Type) where
  pat : X → Term F E X
  guard : Guards E

namespace Solution

/-- Given a side valuation that passes the guards, the rows are exactly
    the instances of this tuple pattern. -/
def Instance (d : Solution F E X) (ρ : Family E V) (θ : X → Ty F V) :=
  d.guard.Holds ρ ∧ ∃ φ, ∀ x, θ x = (d.pat x).eval ρ φ

def lift (τ : X → Term F E X) (d : Solution F E X) : Solution F E X :=
  ⟨fun x => (τ x).subst (fun _ => id) d.pat,d.guard⟩

theorem lift_instance {d : Solution F E X} {τ : X → Term F E X}
    {ρ : Family E V} {θ : X → Ty F V} :
    (d.lift τ).Instance ρ θ ↔
      ∃ ψ, d.Instance ρ ψ ∧ θ = fun x => (τ x).eval ρ ψ := by
  constructor
  · rintro ⟨guards,φ,eq⟩
    refine ⟨fun x => (d.pat x).eval ρ φ,⟨guards,φ,fun _ => rfl⟩,?_⟩
    funext x
    simpa [lift,Term.eval_subst] using eq x
  · rintro ⟨ψ,⟨guards,φ,eq⟩,rfl⟩
    refine ⟨guards,φ,?_⟩
    rw [funext eq]
    simp [lift,Term.eval_subst]

end Solution

namespace Equations

variable [DecidableEq X]

def bind (x : X) (t : Term F E X) (y : X) : Term F E X :=
  if y = x then t else .hole y

theorem bind_fixed {x : X} {t : Term F E X} {ρ : Family E V} {θ : X → Ty F V}
    (eq : θ x = t.eval ρ θ) :
    (fun y => (bind x t y).eval ρ θ) = θ := by
  funext y
  by_cases h : y = x
  · subst y; simp [bind,eq]
  · simp [bind,h,Term.eval]

theorem bind_cover {x : X} {t : Term F E X} {active : List X}
    (used : t.Uses (fun y => y ∈ active)) (free : ¬ t.Occurs x)
    (y : X) (mem : y ∈ active) : (bind x t y).Uses (fun z => z ∈ active.erase x) := by
  unfold bind
  split
  · intro z occ
    have ne : z ≠ x := by rintro rfl; exact free occ
    exact (List.mem_erase_of_ne ne).mpr (used z occ)
  · rename_i ne
    intro z occ
    cases (show z = y from occ)
    exact (List.mem_erase_of_ne ne).mpr mem

def Exact (V : S → Type) (es : Equations F E X) (result : Option (Solution F E X)) :=
  ∀ (ρ : Family E V) θ, es.Holds ρ θ ↔ ∃ d, result = some d ∧ d.Instance ρ θ

theorem Exact.lift {es : Equations F E X} {result : Option (Solution F E X)}
    {x : X} {t : Term F E X}
    (h : Exact V (es.subst (fun _ => id) (bind x t)) result)
    (forced : ∀ (ρ : Family E V) θ, es.Holds ρ θ → θ x = t.eval ρ θ) :
    Exact V es (result.map (Solution.lift (bind x t))) := by
  intro ρ θ
  constructor
  · intro sat
    have sat' : (es.subst (fun _ => id) (bind x t)).Holds ρ θ := by
      rw [holds_subst,bind_fixed (forced ρ θ sat)]
      exact sat
    obtain ⟨d,eq,inst⟩ := (h ρ θ).mp sat'
    exact ⟨_,by rw [eq]; rfl,Solution.lift_instance.mpr
      ⟨θ,inst,(bind_fixed (forced ρ θ sat)).symm⟩⟩
  · rintro ⟨d,eq,inst⟩
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some.mp eq
    obtain ⟨ψ,ok,rfl⟩ := Solution.lift_instance.mp inst
    exact holds_subst.mp ((h ρ ψ).mpr ⟨a,ha,ok⟩)

variable [DecidableEq K]

/-- At most one step per active variable. The last scan costs no fuel.
    Re-scanning the entire substituted problem keeps previously exposed
    side constraints in the problem. -/
def run : Nat → Equations F E X → Option (Solution F E X)
  | fuel,es =>
    match es.scan with
    | .clash => none
    | .agree g => some ⟨Term.hole,g⟩
    | .bind x t =>
      match fuel with
      | 0 => none
      | n+1 =>
        (run n (es.subst (fun _ => id) (bind x t))).map (Solution.lift (bind x t))

theorem run_exact (V : S → Type) (fuel : Nat) {es : Equations F E X} {active : List X}
    (bound : active.length ≤ fuel) (use : es.Uses (fun x => x ∈ active)) :
    Exact V es (run fuel es) := by
  induction fuel generalizing es active with
  | zero | succ =>
    have h := scan_correct (V := V) use
    rw [run]
    cases e : es.scan <;> rw [e] at h
    · intro ρ θ; simp [h ρ θ]
    · rename_i x t
      obtain ⟨mem,used,free,forced⟩ := h
      have pos : 0 < active.length := List.length_pos_of_mem mem
      first
      | omega
      | rename_i n ih
        exact (ih (active := active.erase x)
          (by rw [List.length_erase_of_mem mem]; omega)
          (use.subst (bind_cover used free))).lift forced
    · rename_i g
      intro ρ θ
      constructor
      · intro sat
        exact ⟨_,rfl,(h ρ θ).mp sat,θ,fun _ => rfl⟩
      · rintro ⟨d,e,inst⟩
        cases e
        exact (h ρ θ).mpr inst.1

def solve (es : Equations F E X) := run es.names.length es

theorem solve_exact (V : S → Type) (es : Equations F E X) : Exact V es es.solve :=
  run_exact V _ (Nat.le_refl _) (covered es)

end Equations
end JCA.Thesis
