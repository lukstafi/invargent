import InvarGenT.Progress.Allocation

/- The restriction on recursive allocation is essential. The local
   binding in "let rec x = let y = x in y" disguises a bare self alias. -/
namespace InvarGenT.Progress.Alias
open Runtime Formula

def rhs := Expr.letIn (.bind 1) (.var 0) (.var 1)

def scheme : Scheme := fun t => ∃ n, t = .int n

def body := Expr.assertLe (.lit 1) (.var 0) (.assertLe (.var 0) (.lit 0) (.lit 0))

def client := Expr.letRec 0 scheme rhs body

def program := [Item.recursive 0 scheme rhs []]

theorem allowed : rhs.RecValue (some 0) := by
  refine ⟨trivial,fun next shadow => ?_⟩
  exact fun eq => Nat.zero_ne_one (Option.some.inj ((shadow _).mp eq).1)

theorem alias_any (inv : Invariant) (mode : Mode) (σ : Scheme) (Γ : Env)
    (t : Ty) (inst : σ t) : Judgment inv mode true (Γ.push 0 σ) rhs t := by
  refine .letIn (s := t) (.var inst) (.arm (.inr (.bind ..)) ?_)
  intro Δ binds _
  cases binds
  exact .guards Fin.elim0 Fin.elim0 (fun j => Fin.elim0 j) (fun j => Fin.elim0 j)
    (fun _ => .var rfl)

theorem typed (inv : Invariant) (mode : Mode) (c : Bool) :
    Judgment inv mode c empty client (.int 0) :=
  .letRec allowed (alias_any inv mode scheme _) ⟨_,0,rfl⟩
    (.assertLe (.lit 1) (.var ⟨1,rfl⟩) (Int.le_refl 1)
      (.assertLe (.var ⟨0,rfl⟩) (.lit 0) (Int.le_refl 0) (.lit 0)))

theorem checked (inv : Invariant) : Checked Valid inv empty program := by
  refine ⟨.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr ?_)),trivial⟩
  exact .recursive allowed ⟨_,0,rfl⟩ (alias_any inv .single scheme _) (by simp)

def closed := [Item.define .wild (fun t => t = .int 0) client []]

theorem accepted (inv : Invariant) : Checked Valid inv empty closed := by
  refine ⟨.inr ((ideal_iff _).mpr ((Item.goal_iff ..).mpr ?_)),trivial⟩
  refine .define (.inr ⟨fun _ _ h g => h.trans g.symm,by simp⟩) ⟨_,rfl⟩
    (fun _ _ => .wild _) ?_ (by simp)
  rintro _ rfl
  exact typed _ _ _

theorem covered (P : Coverage) : P.total client := by
  refine ⟨⟨?_,trivial,trivial⟩,trivial,trivial,trivial,trivial,trivial⟩
  exact fun _ _ => ⟨0,fun _ _ => (Matrix.opening_iff ..).mpr ⟨_,.bind⟩⟩

theorem exhaustive (P : Coverage) : P.program closed := by
  intro i member
  obtain rfl := List.mem_singleton.mp member
  exact ⟨covered P,_,0,rfl,fun _ _ => (Matrix.opening_iff ..).mpr ⟨_,.wild⟩⟩

theorem unsupported (s : Scope) : ¬ s.admits client := fun h => h.1

variable {V : Type} {heap : Heap V} {calls : Calls V} {ρ : Store V}

theorem impossible (mode : Mode) (inv : Invariant) (ext : External) (v : V) :
    ¬ ∀ t, scheme t → HasAt mode inv ext heap v t := by
  intro all
  have zero := (all _ ⟨0,rfl⟩).integer
  have one := (all _ ⟨1,rfl⟩).integer
  have : (0 : Int) = 1 := Node.integer.inj (zero.symm.trans one)
  contradiction

/-- No relational evaluation can leave the binding, even on a heap
    with every possible allocation available. -/
theorem stuck :
    (∀ v, ¬ Eval heap calls ρ client v) ∧
    (∀ δ e, ¬ Visit heap calls ρ client δ e) ∧ ¬ Gap heap calls ρ client := by
  refine ⟨?_,?_,fun gap => by cases gap⟩
  · intro _ trace
    cases trace with
    | letRec built => exact built_shape built
  · intro _ _ step
    cases step with
    | direct d => cases d
    | recBody built => exact built_shape built

end InvarGenT.Progress.Alias

namespace InvarGenT.Progress.Alias
open Runtime

variable {V : Type} {M : Machine V} {ρ : Store V}

/-- If an implementation commits to an arbitrary address and enters the
    body, one of its two assertions must fail or read a non-integer. -/
theorem force (ints : ∀ n, M.heap (M.integer n) = .integer n) (v : V) :
    M.run 3 (ρ.push 0 v) body = .fault .assertion ∨
      M.run 3 (ρ.push 0 v) body = .fault .shape := by
  simp only [body,Machine.run,Machine.step,Bind.bind,Outcome.thenRun,Store.push,if_true,
    Machine.read,ints]
  cases M.heap v <;> try exact .inr rfl
  rename_i n
  left
  by_cases h : 1 ≤ n
  · simp [h,show ¬ n ≤ 0 by omega]
  · simp [h]

theorem forced_run (ints : ∀ n, M.heap (M.integer n) = .integer n) :
    M.run 4 ρ client = .fault .assertion ∨ M.run 4 ρ client = .fault .shape :=
  force ints (M.recursive ρ 0 rhs)

end InvarGenT.Progress.Alias
