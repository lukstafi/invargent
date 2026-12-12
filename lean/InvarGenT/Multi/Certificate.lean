import InvarGenT.Multi.Compact
import InvarGenT.Symbolic.Witness

/- Submit a whole tuple by universally binding the outputs and assuming
   all the equations. Scope and freshness are checked separately. -/
namespace InvarGenT.Lattice.Multi
open Symbolic SortModel
variable {p : Order}

theorem compiled_reads (t : Tree p) : t.compile.reads = t.reads := by
  induction t <;> simp_all [Tree.compile,Tree.reads,Term.reads]

private theorem safe_goals (pre : List p.model.language.Atom) (gs : List (Edge p)) :
    Safe pre (compile gs) := by
  induction gs with
  | nil => trivial
  | cons e gs ih => exact ⟨trivial,ih⟩

private theorem compiled_pre (es : List (Edge p)) (w : p.World) (ρ : Values p.model.language) :
    atoms w ρ (es.map Edge.compile) ↔ Satisfies (p.powerset w) ρ es := by
  simp only [atoms,List.forall_mem_map,Satisfies]
  exact forall_congr' fun e => forall_congr' fun _ => e.compile_iff w ρ

namespace Task
variable (D : Task p)

def checkScope (t : Terms p) := D.hidden.all (fun x =>
  inScope (D.available x) (binding x (t x).compile))

theorem checkScope_iff (t : Terms p) : D.checkScope t ↔ D.Scoped t := by
  rw [checkScope,List.all_eq_true]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [scope_iff]
  simp only [binding,compiled_reads]
  exact and_iff_left (fun h => of_decide_eq_true (List.mem_filter.mp h).2 hx)

def equations (t : Terms p) : List p.model.language.Atom :=
  D.hidden.map fun x => (binding x (t x).compile).equation

def pinned (t : Terms p) : p.Formula :=
  .imp (D.pre.map Edge.compile) (.all D.hidden (.imp (D.equations t) (compile D.goals)))

def request : p.Formula :=
  .imp (D.pre.map Edge.compile) (.ex D.hidden (compile D.goals))

def Fresh := ∀ x ∈ Point.names D.pre, x ∉ D.hidden

theorem safe_iff (t : Terms p) : Safe [] (D.pinned t) ↔ D.Fresh := by
  rw [pinned,Safe,Safe,Safe,List.nil_append,and_iff_left (safe_goals ..)]
  simp only [Fresh,Point.names,List.forall_mem_flatMap,List.forall_mem_map]
  change (∀ e ∈ D.pre, ∀ x ∈ e.left.compile.reads ++ e.right.compile.reads,
    x ∉ D.hidden) ↔ _
  simp only [compiled_reads]

variable {t : Terms p}

theorem pins_iff (sc : D.Scoped t) (w : p.World) (ρ τ : Values p.model.language) :
    atoms w (Symbolic.write D.hidden ρ τ) (D.equations t) ↔
      Symbolic.write D.hidden ρ τ = D.assign (p.powerset w) ρ t := by
  have same (x : Name) (m : x ∈ D.hidden) :
      (t x).compile.eval w (Symbolic.write D.hidden ρ τ) = (t x).eval (p.powerset w) ρ := by
    rw [← Tree.compile_eq]
    apply Term.local_eval
    rw [compiled_reads]
    exact fun y h => write_out _ _ (of_decide_eq_true (List.mem_filter.mp (sc x m y h)).2)
  simp only [atoms,equations,List.forall_mem_map,Binding.defines]
  constructor
  · intro all
    funext x
    by_cases m : x ∈ D.hidden
    · rw [assign,if_pos m,← same x m]
      exact all x m
    · exact (write_out _ _ m).trans (if_neg m).symm
  · intro eq x m
    change Symbolic.write D.hidden ρ τ x = (t x).compile.eval w (Symbolic.write D.hidden ρ τ)
    rw [same x m,eq,assign,if_pos m]

theorem pinned_iff (sc : D.Scoped t) (w : p.World) (ρ : Values p.model.language) :
    (D.pinned t).Holds w ρ ↔
    (Satisfies (p.powerset w) ρ D.pre →
      Satisfies (p.powerset w) (D.assign (p.powerset w) ρ t) D.goals) := by
  rw [pinned,Form.holds_imp,compiled_pre,Form.holds_all]
  simp only [Form.holds_imp,D.pins_iff sc,compile_iff]
  constructor
  · intro h good
    let τ : Values p.model.language := fun x => (t x).eval (p.powerset w) ρ
    exact h good τ rfl
  · intro h good τ eq
    rw [eq]
    exact h good

/-- The checked formula entails the original existential. Equation
    pinning uses the same world as the caller. -/
theorem discharge (sc : D.Scoped t) (w : p.World) (ρ : Values p.model.language)
    (h : (D.pinned t).Holds w ρ) : D.request.Holds w ρ := by
  rw [request,Form.holds_imp,compiled_pre,Form.holds_ex]
  intro pre
  exact ⟨fun x => (t x).eval (p.powerset w) ρ,
    (compile_iff ..).mpr ((D.pinned_iff sc w ρ).mp h pre)⟩

def certify (t : Terms p) := D.checkScope t && p.accept (D.pinned t)

/-- Exactness of the existing finite bitvector checker for this format. -/
theorem certify_iff (t : Terms p) :
    D.certify t ↔ D.Fresh ∧ D.Solution .finiteJoins t := by
  rw [certify,Bool.and_eq_true,checkScope_iff,p.accept_iff,safe_iff]
  constructor
  · rintro ⟨sc,fresh,ok⟩
    refine ⟨fresh,sc,fun a neg ρ pre e m => ?_⟩
    apply (D.inst_iff ..).mp
    apply (Lattice.valid_iff ..).mp _ a neg ρ pre
    apply (compiled ..).mpr
    intro w τ hp
    apply (D.inst_iff ..).mpr
    exact (D.pinned_iff sc w τ).mp (ok w τ) hp _ m
  · rintro ⟨fresh,sc,good⟩
    exact ⟨sc,fresh,fun w ρ => (D.pinned_iff sc w ρ).mpr (good _ (p.negative w) ρ)⟩

theorem replay {r : Reading}
    (fresh : D.Fresh) (ok : D.Solution r t) :
    D.certify t ∧ ∀ w ρ, D.request.Holds w ρ := by
  obtain ⟨sc,good⟩ := ok
  have valid : D.certify t := by
    refine (D.certify_iff _).mpr ⟨fresh,sc,fun a neg => good a ?_⟩
    cases r
    · exact neg
    · exact a.binary_of_negative neg
  exact ⟨valid,fun w ρ => D.discharge sc _ _ (p.valid (Bool.and_eq_true_iff.mp valid).2 w ρ)⟩

theorem delivered {r : Reading} {d : Direction} {budget : Nat}
    (fresh : D.Fresh) (ok : D.extract r budget d = some t) :
    D.certify t ∧ ∀ w ρ, D.request.Holds w ρ :=
  D.replay fresh (D.extract_sound ok)

end Task
end InvarGenT.Lattice.Multi
