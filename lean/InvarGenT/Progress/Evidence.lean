import InvarGenT.Progress.Run

namespace InvarGenT.Progress
open Runtime

variable {V : Type} {heap : Heap V} {calls : Calls V}

/-- A cutoff carries a path with one genuine Visit per level. -/
inductive Depth (heap : Heap V) (calls : Calls V) : Nat → Store V → Expr → Prop where
  | zero {ρ e} : Depth heap calls 0 ρ e
  | step {n ρ e δ f} : Visit heap calls ρ e δ f → Depth heap calls n δ f →
      Depth heap calls (n+1) ρ e

def Failed (heap : Heap V) (calls : Calls V) (ρ : Store V) (l r : Expr) :=
  ∃ u v m n, Eval heap calls ρ l u ∧ Eval heap calls ρ r v ∧
    heap u = .integer m ∧ heap v = .integer n ∧ n < m

/-- Every matching pattern has a guard witnessed false. No terminating
    evaluation is demanded for the later guards of a skipped arm. -/
def Blocked (heap : Heap V) (calls : Calls V) (saved : Store V) (arg : V)
    (p : Pat) {m : Nat} (l r : Fin m → Expr) : Prop :=
  ∀ vs, Matches heap p arg vs → ∃ j, Failed heap calls (saved.extend vs) (l j) (r j)

inductive Gap (heap : Heap V) (calls : Calls V) : Store V → Expr → Prop where
  | opening {ρ p rhs e v} :
      Eval heap calls ρ rhs v → (∀ vs, ¬ Matches heap p v vs) →
      Gap heap calls ρ (.letIn p rhs e)
  | application {ρ f a fn arg saved n} {p : Fin n → Pat} {m : Fin n → Nat}
      {l r : (i : Fin n) → Fin (m i) → Expr} {e : Fin n → Expr} :
      Eval heap calls ρ f fn → Eval heap calls ρ a arg →
      heap fn = .closure saved (.abs p m l r e) →
      (∀ i, Blocked heap calls saved arg (p i) (l i) (r i)) →
      Gap heap calls ρ (.app f a)

def Exposed (heap : Heap V) (calls : Calls V) (ρ : Store V) (e : Expr) :=
  ∃ δ f, Reaches heap calls ρ e δ f ∧ Gap heap calls δ f

theorem Exposed.here {ρ e} (miss : Gap heap calls ρ e) : Exposed heap calls ρ e :=
  ⟨ρ,e,.here,miss⟩

theorem before {ρ e δ f η g} (step : Visit heap calls ρ e δ f)
    (path : Reaches heap calls δ f η g) : Reaches heap calls ρ e η g := by
  induction path with
  | here => exact .next .here step
  | next _ go ih => exact .next ih go

theorem Exposed.step {ρ e δ f} (go : Visit heap calls ρ e δ f)
    (miss : Exposed heap calls δ f) : Exposed heap calls ρ e := by
  obtain ⟨_,_,path,h⟩ := miss
  exact ⟨_,_,before go path,h⟩

/-- Partial success, genuine depth or a reachable coverage gap.
    No case allows a shape, assertion, reject or primitive fault. -/
def Correct (heap : Heap V) (calls : Calls V) (n : Nat) (ρ : Store V) (e : Expr) :=
  Outcome.Reports (Eval heap calls ρ e) (Depth heap calls n ρ e) (Exposed heap calls ρ e)

theorem Correct.descend {ρ e δ f n x} (go : Visit heap calls ρ e δ f)
    (result : Correct heap calls n δ f x) :
    Outcome.Reports (Eval heap calls δ f) (Depth heap calls (n+1) ρ e)
      (Exposed heap calls ρ e) x :=
  Outcome.Reports.map result (fun _ => id) (.step go) (Exposed.step go)

namespace Machine
variable (M : Machine V) (s : Scope) (mode : Mode) (inv : Invariant) (ext : External)

def Sound (n : Nat) (run : Runner V) :=
  ∀ {ρ e}, s.admits e → ReadyAt mode inv ext M.heap ρ e →
    Correct M.heap M.calls n ρ e (run ρ e)

end Machine
end InvarGenT.Progress
