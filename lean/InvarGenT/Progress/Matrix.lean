import InvarGenT.Progress.Guard

namespace InvarGenT.Progress
open Runtime View

structure Matrix where
  {rows : Nat}
  p : Fin rows → Pat
  m : Fin rows → Nat
  l : (i : Fin rows) → Fin (m i) → Expr
  r : (i : Fin rows) → Fin (m i) → Expr

namespace Matrix

def opening (p : Pat) : Matrix :=
  ⟨(fun _ : Fin 1 => p), fun _ => 0, fun _ => Fin.elim0, fun _ => Fin.elim0⟩

def trueAt (Δ : Bindings) (l r : Expr) :=
  ∃ x y, Computes Δ l x ∧ Computes Δ r y ∧ x ≤ y

variable (A : Matrix)

def accepts (a : View) :=
  ∃ i Δ, Capture (A.p i) a Δ ∧ ∀ j, trueAt Δ (A.l i j) (A.r i j)

def covers (declared : Ctor → Prop) (possible : Ty → Prop) (d : Nat) (t : Ty) :=
  ∀ a, Legal declared possible d t a → A.accepts a

/-- The converse needs enough depth to inspect the patterns and enough
    information in each binding list to evaluate all its guards. -/
def arithmetic (declared : Ctor → Prop) (possible : Ty → Prop) (d : Nat) (t : Ty) :=
  ∀ a, Legal declared possible d t a → ∀ i Δ, Capture (A.p i) a Δ →
    ∀ j, ∃ x y, Computes Δ (A.l i j) x ∧ Computes Δ (A.r i j) y

variable {V : Type} {mode : Mode} {inv : Invariant} {ext : External}
    {heap : Heap V} {calls : Calls V} {s : Scope} {M : Machine V}

def stuck (heap : Heap V) (calls : Calls V) (ρ : Store V) (v : V) :=
  ∀ i, Blocked heap calls ρ v (A.p i) (A.l i) (A.r i)

variable {A} {declared : Ctor → Prop} {possible : Ty → Prop} {d : Nat} {t : Ty}

theorem accepts.enabled {a v} (ok : A.accepts a)
    (obs : Describes heap (HasAt mode inv ext heap) v a) (ρ : Store V) :
    ¬ A.stuck heap calls ρ v := by
  intro skipped
  obtain ⟨i,Δ,pat,guards⟩ := ok
  obtain ⟨vs,hit,env⟩ := pat.matching obs
  obtain ⟨j,_,_,_,_,el,er,hl,hr,bad⟩ := skipped i vs hit
  obtain ⟨_,_,l,r,le⟩ := guards j
  rw [Node.integer.inj (hl.symm.trans (l.exact env el)),
    Node.integer.inj (hr.symm.trans (r.exact env er))] at bad
  exact (Int.not_lt.mpr le) bad

theorem covers.enabled (ok : A.covers declared possible d t)
    (coverage : Covered heap declared) (may : ∀ v t, HasAt mode inv ext heap v t → possible t)
    {v} (typed : HasAt mode inv ext heap v t) (ρ : Store V) : ¬ A.stuck heap calls ρ v := by
  obtain ⟨_,legal,obs⟩ := observe coverage may d typed
  exact (ok _ legal).enabled obs ρ

theorem opening_iff (p : Pat) (a : View) :
    (opening p).accepts a ↔ ∃ Δ, Capture p a Δ := by
  constructor
  · rintro ⟨_,_,match',_⟩
    exact ⟨_,match'⟩
  · rintro ⟨_,match'⟩
    exact ⟨(0 : Fin 1),_,match',fun j => Fin.elim0 j⟩

theorem covered_let {p : Pat} (ok : (opening p).covers declared possible d t)
    (coverage : Covered heap declared) (may : ∀ v t, HasAt mode inv ext heap v t → possible t)
    {v} (typed : HasAt mode inv ext heap v t) : ∃ vs, Matches heap p v vs := by
  obtain ⟨_,legal,obs⟩ := observe coverage may d typed
  obtain ⟨_,match'⟩ := (opening_iff ..).mp (ok _ legal)
  obtain ⟨_,hit,_⟩ := match'.matching obs
  exact ⟨_,hit⟩

theorem blocked {v a} (mem : M.Storage s) (deep : ∀ i, FitsDepth d (A.p i))
    (legal : Legal declared possible d t a)
    (obs : Describes M.heap (HasAt mode inv ext M.heap) v a)
    (guards : ∀ i Δ, Capture (A.p i) a Δ →
      ∀ j, ∃ x y, Computes Δ (A.l i j) x ∧ Computes Δ (A.r i j) y)
    (no : ¬ A.accepts a) : ∀ ρ, A.stuck M.heap M.calls ρ v := by
  intro ρ i vs hit
  obtain ⟨Δ,pat,env⟩ := capture_of (deep i) hit legal obs
  obtain ⟨j,miss⟩ := Classical.not_forall.mp
    (show ¬ ∀ j, trueAt Δ (A.l i j) (A.r i j) from fun all => no ⟨i,Δ,pat,all⟩)
  obtain ⟨x,y,l,r⟩ := guards i Δ pat j
  obtain ⟨u,el,hl⟩ := l.realized mem env ρ
  obtain ⟨w,er,hr⟩ := r.realized mem env ρ
  exact ⟨j,u,w,x,y,el,er,hl,hr,Int.lt_of_not_ge (fun le => miss ⟨x,y,l,r,le⟩)⟩

theorem counterexample (mem : M.Storage s) (deep : ∀ i, FitsDepth d (A.p i))
    (guards : A.arithmetic s.ctor (Live (HasAt mode inv ext M.heap)) d t)
    (bad : ¬ A.covers s.ctor (Live (HasAt mode inv ext M.heap)) d t) :
    ∃ v, HasAt mode inv ext M.heap v t ∧ ∀ ρ, A.stuck M.heap M.calls ρ v := by
  classical
  obtain ⟨a,h⟩ := Classical.not_forall.mp bad
  have legal := (Classical.not_imp.mp h).1
  have no := (Classical.not_imp.mp h).2
  obtain ⟨v,typed,obs⟩ := realize mem legal
  exact ⟨v,typed,blocked mem deep legal obs (guards a legal) no⟩

/-- With actual field inhabitance on the observation frontier, coverage
    of arithmetic rows is exact at the given type. -/
theorem exact_coverage (mem : M.Storage s) (deep : ∀ i, FitsDepth d (A.p i))
    (guards : A.arithmetic s.ctor (Live (HasAt mode inv ext M.heap)) d t) (ρ : Store V) :
    A.covers s.ctor (Live (HasAt mode inv ext M.heap)) d t ↔
      ∀ v, HasAt mode inv ext M.heap v t → ¬ A.stuck M.heap M.calls ρ v := by
  constructor
  · exact fun ok v good => ok.enabled mem.known (fun _ _ h => ⟨_,h⟩) good ρ
  · intro all
    apply Classical.byContradiction
    intro bad
    obtain ⟨v,typed,stuck⟩ := counterexample mem deep guards bad
    exact all v typed (stuck ρ)

end Matrix
end InvarGenT.Progress
