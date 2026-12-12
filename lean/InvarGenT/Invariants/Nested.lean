import InvarGenT.Invariants.Route
import InvarGenT.Invariants.Guard

namespace InvarGenT.Invariants.Examples
open Formula Runtime.Retry

/- Move the guard to an enclosing identity function. Its parameter y has
   type Integer n. Inside its body, h has no guard at all and n is in
   scope. The body returns y after declaring h. -/

def enclosing (g : List Test) : Spec :=
  ⟨[.num 1], g, .arr (.int (.var 1)) (.int (.var 1))⟩

def route (g : List Test) := Route.rhs (enclosing g) .here

def hidden : Spec := ⟨[], [], .arr (pkt 1) .bool⟩

def body (gate : Gate) (C : Scope) (ρ : Val) :=
  let ctx := start.push 12 (fun t => t = .int (num ρ 1))
  let output := Expected.ordinary (.int (num ρ 1))
  let block := Block.bind 2 hidden bad (.finish (.var 12))
  block.goal gate nonnegative C ρ ctx output

def nested (g : List Test) (gate : Gate) :=
  (route g).Required Scope.empty (valuation 0)
    (fun ρ => (body gate ((route g).scope Scope.empty) ρ).Holds)

theorem body_iff (gate : Gate) {C : Scope} (bound : Var.num 1 ∈ C.universal) (ρ : Val) :
    (body gate C ρ).Holds ↔ gate C hidden = true ∧ num ρ 1 < 0 := by
  have same (w u : Val) : num (C.enter hidden ρ w u) 1 = num ρ 1 := by
    have old : Var.num 1 ∉ C.fresh hidden := fun h => ((Scope.new_name ..).mp h).2.2.1 bound
    simp only [num, Scope.enter, Scope.bind, replace, if_neg old]
    rfl
  have admits (ν : Val) : hidden.admits ν := by simp [Spec.admits, hidden]
  rw [body, Block.holds_bind]
  constructor
  · rintro ⟨_,w,check,_⟩
    have ok := (bad_iff ..).mp (check w (admits _))
    exact ⟨ok.1, (same w w) ▸ ok.2⟩
  · rintro ⟨yes,neg⟩
    refine ⟨bad_value, ρ, ?_, ⟨ρ,admits _⟩, ?_⟩
    · intro u _
      exact (bad_iff ..).mpr ⟨yes, (same ρ u).symm ▸ neg⟩
    · exact ⟨trivial, _, rfl, rfl⟩

theorem shared (g : List Test) (w u : Val) :
    Scope.empty.enter (enclosing g) (valuation 0) w u =
    Scope.empty.enter (guarded g) (valuation 0) w u := by
  have fresh (x : Var) : x ∈ Scope.empty.fresh (enclosing g) ↔
      x ∈ Scope.empty.fresh (guarded g) := by
    simp [Scope.new_name, enclosing, guarded, Spec.names, Annotation.fv, Index.fv, pkt]
  funext x
  simp only [Scope.enter, Scope.bind, replace, fresh]
  rfl

theorem nested_iff (g : List Test) (gate : Gate) :
    nested g gate ↔ gate ((route g).scope Scope.empty) hidden = true ∧ ∃ w, confined g w := by
  have bound : Var.num 1 ∈ ((Route.rhs (enclosing g) .here).scope Scope.empty).universal := List.mem_cons_self ..
  have same (w u : Val) : (enclosing g).admits
      (Scope.empty.enter (enclosing g) (valuation 0) w u) ↔ admitted g w u := by
    rw [shared]
    rfl
  simp only [nested, route, Route.Required, same, body_iff gate bound, confined]
  constructor
  · rintro ⟨w,⟨u,h⟩,all⟩
    exact ⟨(all u h).1,w,⟨u,h⟩,fun j hj => (all j hj).2⟩
  · rintro ⟨ok,w,alive,neg⟩
    exact ⟨w,alive,fun j hj => ⟨ok,neg j hj⟩⟩

/-- Inspecting only the innermost guard misses the outer quantifier that
    ties n to k. The continuation of the identity has no such guard. -/
theorem nested_control :
    ¬ nested [] Scope.allow ∧
    nested correlated Scope.allow ∧
    ¬ nested (constrained 2) Scope.allow ∧
    nested correlated Scope.guardAware ∧
    ¬ nested correlated ((route correlated).protectedGate Scope.empty) := by
  simp only [nested_iff]
  have witness : ∃ w, confined correlated w :=
    ⟨valuation (-1), (confined_correlated _).mpr (by decide)⟩
  refine ⟨?_, ⟨rfl,witness⟩, ?_, ⟨rfl,witness⟩, ?_⟩
  · rintro ⟨_,w,_,all⟩
    exact (by decide : ¬ num (valuation 2) 1 < 0)
      (all (valuation 2) (by simp [admitted, Spec.admits, guarded]))
  · rintro ⟨_,w,⟨u,hu⟩,all⟩
    have h := (admitted_constrained ..).mp hu
    have neg := all u hu
    rw [h.1, h.2] at neg
    contradiction
  · rintro ⟨ok,_⟩
    contradiction

theorem lexical_route :
    (route correlated).permit Scope.empty hidden = false ∧
    (Route.cont (enclosing correlated) .here).permit Scope.empty localGood = true ∧
    (route []).permit Scope.empty hidden = true := by decide

/-- Any enclosing guard that admits the real packet from the runtime
    example must reject this declaration under the protected gate. -/
theorem protected_nested (g : List Test) (w u : Val) (admits : admitted g w u)
    (two : num u 1 = 2) : ¬ nested g ((route g).protectedGate Scope.empty) := by
  intro checked
  refine Route.no_vacuous_reject (r := route g) (s := hidden) (x := 2)
    (a := pkt 1) (b := .bool) (n := 1) (m := fun _ => 0) (p := fun _ => .wild)
    (l := fun _ => Fin.elim0) (q := fun _ => Fin.elim0) (body := fun _ => .reject)
    (env := fun ρ => start.push 12 (fun t => t = .int (num ρ 1)))
    (out := fun ρ => .ordinary (.int (num ρ 1))) (rest := .finish (.var 12))
    (τ := valuation 0) (round := 1) (ext := ext)
    rfl coverage rounds 0 (fun t => ⟨_,.wild t⟩) rfl rfl
    (Scope.Varies.refl Scope.empty _) ?_ checked
  refine ⟨w,u,?_,valuation 0,valuation 0,.box,[],?_,?_,.wild _⟩
  · rw [shared]
    exact admits
  · simp [Spec.admits, hidden]
  · change Runtime.Has (facts 1) ext heap .box (packet (num u 1))
    rw [two]
    exact packet_two

end InvarGenT.Invariants.Examples
