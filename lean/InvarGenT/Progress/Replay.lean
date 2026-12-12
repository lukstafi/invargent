import InvarGenT.Progress.Depth

namespace InvarGenT.Progress
open Runtime Outcome View

def arithmeticDepth : Expr → Nat
  | .lit _ | .var _ => 1
  | .add a b => max (arithmeticDepth a) (arithmeticDepth b) + 1
  | .scale _ a => arithmeticDepth a + 1
  | _ => 0

variable {V : Type} {M : Machine V} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}

theorem Computes.run (mem : M.Storage s) {Δ e x vs}
    (env : Aligned (HasAt mode inv ext M.heap) vs Δ)
    (expr : Computes Δ e x) (ρ : Store V) {d} (enough : arithmeticDepth e ≤ d) :
    ∃ v, M.run d (ρ.extend vs) e = .value v ∧ M.heap v = .integer x := by
  induction expr generalizing d with
  | lit m =>
    cases d with
    | zero => contradiction
    | succ => exact ⟨_,rfl,mem.integer m⟩
  | var eq =>
    cases d with
    | zero => contradiction
    | succ => exact ⟨_,rfl,read_binding eq env ρ⟩
  | add _ _ il ir =>
    cases d with
    | zero => contradiction
    | succ d =>
      rw [arithmeticDepth,Nat.succ_le_succ_iff,Nat.max_le] at enough
      obtain ⟨v,l,vh⟩ := il enough.1
      obtain ⟨w,r,wh⟩ := ir enough.2
      refine ⟨_,?_,mem.integer _⟩
      simp only [Machine.run,Machine.step,l,r,Bind.bind,Outcome.thenRun,Machine.read,vh,wh]
  | scale _ _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      obtain ⟨v,l,vh⟩ := ih (Nat.le_of_succ_le_succ enough)
      refine ⟨_,?_,mem.integer _⟩
      simp only [Machine.run,Machine.step,l,Bind.bind,Outcome.thenRun,Machine.read,vh]

namespace Matrix

def cost (A : Matrix) := peak fun i => peak fun j =>
  max (arithmeticDepth (A.l i j)) (arithmeticDepth (A.r i j))

variable {A : Matrix}

theorem failed (mem : M.Storage s) {i Δ vs}
    (env : Aligned (HasAt mode inv ext M.heap) vs Δ)
    (guards : ∀ j, ∃ x y, Computes Δ (A.l i j) x ∧ Computes Δ (A.r i j) y)
    (no : ¬ ∀ j, trueAt Δ (A.l i j) (A.r i j)) (ρ : Store V)
    {d} (enough : A.cost ≤ d) :
    (Outcome.first fun j => M.compare (M.run d) (ρ.extend vs) (A.l i j) (A.r i j)) =
      .value (some ()) := by
  let checks := fun j => M.compare (M.run d) (ρ.extend vs) (A.l i j) (A.r i j)
  have h : Reports (Attempt (fun _ => True) (∀ j, trueAt Δ (A.l i j) (A.r i j)))
      False False (first checks) := by
    apply first_reports
    intro j
    have bounds : max (arithmeticDepth (A.l i j)) (arithmeticDepth (A.r i j)) ≤ d :=
      Nat.le_trans (below (fun k =>
        max (arithmeticDepth (A.l i k)) (arithmeticDepth (A.r i k))) j) (Nat.le_trans (below
          (fun a => peak fun b => max (arithmeticDepth (A.l a b)) (arithmeticDepth (A.r a b))) i) enough)
    obtain ⟨x,y,l,r⟩ := guards j
    obtain ⟨v,vl,vh⟩ := Computes.run mem env l ρ (Nat.max_le.mp bounds).1
    obtain ⟨w,wr,wh⟩ := Computes.run mem env r ρ (Nat.max_le.mp bounds).2
    simp only [checks,Machine.compare,vl,wr,Bind.bind,Outcome.thenRun,Machine.read,vh,wh]
    split
    · exact ⟨_,_,l,r,by assumption⟩
    · trivial
  change first checks = _
  cases eq : first checks <;> rw [eq] at h <;> try exact False.elim h
  rename_i o
  cases o with
  | none => exact (no h).elim
  | some => rfl

end Matrix
end InvarGenT.Progress

namespace InvarGenT.Progress.Matrix
open Runtime Outcome View

variable {V : Type} {M : Machine V} {s : Scope} {mode : Mode} {inv : Invariant} {ext : External}

/-- Once the budget covers the guards, the actual ordered dispatcher
    misses on this input without evaluating a single branch body. -/
theorem rejected {A : Matrix} {v a declared possible d t} (mem : M.Storage s)
    (deep : ∀ i, FitsDepth d (A.p i)) (legal : Legal declared possible d t a)
    (obs : Describes M.heap (HasAt mode inv ext M.heap) v a)
    (guards : ∀ i Δ, Capture (A.p i) a Δ →
      ∀ j, ∃ x y, Computes Δ (A.l i j) x ∧ Computes Δ (A.r i j) y)
    (no : ¬ A.accepts a) {e : Fin A.rows → Expr} {fn saved}
    (atFn : M.heap fn = .closure saved (.abs A.p A.m A.l A.r e))
    {k} (enough : A.cost ≤ k) : M.dispatch (M.run k) fn v = .unmatched := by
  let rows := fun i => M.attempt (M.run k) saved v (A.p i) (A.l i) (A.r i) (e i)
  have missed : rows = fun _ => .value none := by
    funext i
    unfold rows
    rw [Machine.attempt]
    cases eq : M.probe (A.p i) v with
    | none => rfl
    | some vs =>
      have known := ((mem.closed _ _ _ atFn).2 i).1
      have hit := (Machine.probe_iff mem known).mp eq
      obtain ⟨Δ,pat,env⟩ := capture_of (deep i) hit legal obs
      have bad := failed mem env (guards i Δ pat)
        (fun all => no ⟨i,Δ,pat,all⟩) saved enough
      simp only [bad]
      rfl
  have skipped (m : Nat) :
      first (fun _ : Fin m => Outcome.value (none : Option V)) = .value none := by
    induction m with
    | zero => rfl
    | succ m ih => exact ih
  unfold rows at missed
  simp only [Machine.dispatch,atFn,missed,skipped]
  rfl

end InvarGenT.Progress.Matrix
