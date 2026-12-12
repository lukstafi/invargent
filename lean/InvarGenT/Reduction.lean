import InvarGenT.Contexts

namespace InvarGenT.Context
open Formula

def Uniform (inv : Invariant) (e : Expr) :=
  ∀ {W : Type} (c : Bool) (Γ : Context W) (t : Family W),
    (∀ w, (gen inv c (Γ w) e (t w)).Holds) → Derives inv c Γ e t

variable {W : Type} {inv : Invariant} {Γ : Context W} {c recv : Bool} {s t : Family W}

theorem uniform_arm {p : Pat} {m : Nat} {l r : Fin m → Expr} {e : Expr}
    (il : ∀ j, Uniform inv (l j)) (ir : ∀ j, Uniform inv (r j)) (ie : Uniform inv e)
    (valid : ∀ w, (clauseGoal inv recv (Γ w) p
      (fun j Δ => gen inv false Δ (l j))
      (fun j Δ => gen inv false Δ (r j)) e
      (fun Δ => gen inv c Δ e) (s w) (t w)).Holds) :
    Arm inv recv c Γ p l r e s t := by
  let P := fun (z : MatchWorld inv recv p s) (g : GuardIndices m) =>
    (∀ j, (gen inv false (matched Γ z) (l j) (.int (g.1 j))).Holds) ∧
    (∀ j, (gen inv false (matched Γ z) (r j) (.int (g.2 j))).Holds) ∧
    (passes g → (gen inv c (matched Γ z) e (t z.base)).Holds)
  simp only [clauseGoal, Holds, fitGoal_iff, Pat.up_iff, holds_each] at valid
  refine .arm P ?_ ?_ ?_ ?_ ?_
  · by_cases h : e = .reject
    · exact .inl h
    · exact .inr fun w => (valid w).1.resolve_left h
  · intro z
    obtain ⟨a,b,h⟩ := (valid z.base).2 z.fresh z.fact
    exact ⟨(a,b), h⟩
  · exact fun j => il j _ _ _ fun z => z.fact.1 j
  · exact fun j => ir j _ _ _ fun z => z.fact.2.1 j
  · exact ie _ _ _ fun z => z.val.fact.2.2 z.property

/-- Each hidden context contains exactly the witnesses allowed by the
    generated subgoals. No Skolem function has to be expressed as an
    index term. -/
theorem reconstruct (inv : Invariant) (e : Expr) : Uniform inv e := by
  induction e with
  | var x =>
    intro W c Γ t h
    simp only [gen, Holds, exists_eq_right] at h
    exact .var h
  | lit n =>
    intro W c Γ t h
    exact .equ h (.lit n)
  | add a b ia ib =>
    intro W c Γ t h
    let P := fun (w : W) (p : Int × Int) =>
      (gen inv false (Γ w) a (.int p.1)).Holds ∧ (gen inv false (Γ w) b (.int p.2)).Holds ∧
        Ty.int (p.1+p.2) = t w
    refine .hide P ?_ ?_
    · intro w
      obtain ⟨m,n,ok⟩ := h w
      exact ⟨(m,n), ok⟩
    · refine .equ (s := fun z => .int (z.fresh.1+z.fresh.2)) (fun z => z.fact.2.2) ?_
      exact .add (fun z : Extension P => z.fresh.1) (fun z : Extension P => z.fresh.2)
        (ia _ _ _ (fun z => z.fact.1)) (ib _ _ _ (fun z => z.fact.2.1))
  | scale k a ia =>
    intro W c Γ t h
    let P := fun w n => (gen inv false (Γ w) a (.int n)).Holds ∧ Ty.int (k*n) = t w
    refine .hide P h ?_
    refine .equ (s := fun z => .int (k*z.fresh)) (fun z => z.fact.2) ?_
    exact .scale k Extension.fresh (ia _ _ _ fun z => z.fact.1)
  | ctor k args ih =>
    intro W c Γ t h
    let P := fun w (ab : k.Public × k.Hidden) =>
      k.result ab.1 = t w ∧ k.guard ab.1 ab.2 ∧
      ∀ i, (gen inv false (Γ w) (args i) (k.field ab.1 ab.2 i)).Holds
    refine .hide P ?_ ?_
    · intro w
      obtain ⟨a,b,eq,guard,parts⟩ := h w
      exact ⟨(a,b), eq, guard, holds_each.mp parts⟩
    · refine .equ (s := fun z => k.result z.fresh.1) (fun z => z.fact.1) ?_
      exact .ctor (fun z : Extension P => z.fresh.1) (fun z : Extension P => z.fresh.2) (fun z => z.fact.2.1)
        fun i => ih i _ _ _ fun z => z.fact.2.2 i
  | app f a fi ai =>
    intro W c Γ t h
    let P := fun w u => (gen inv false (Γ w) f (.arr u (t w))).Holds ∧
      (gen inv false (Γ w) a u).Holds
    refine .hide P h ?_
    exact .app Extension.fresh (fi _ _ _ fun z => z.fact.1) (ai _ _ _ fun z => z.fact.2)
  | abs p m l r e il ir ie =>
    intro W c Γ t h
    let P := fun w (ab : Ty × Ty) => Ty.arr ab.1 ab.2 = t w ∧
      ∀ i, (clauseGoal inv c (Γ w) (p i) (fun j Δ => gen inv false Δ (l i j))
        (fun j Δ => gen inv false Δ (r i j)) (e i) (fun Δ => gen inv c Δ (e i))
        ab.1 ab.2).Holds
    refine .hide P ?_ ?_
    · intro w
      obtain ⟨a,b,eq,arms⟩ := h w
      exact ⟨(a,b), eq, holds_each.mp arms⟩
    · refine .equ (s := fun z => .arr z.fresh.1 z.fresh.2) (fun z => z.fact.1) ?_
      refine .abs (fun z : Extension P => z.fresh.1) (fun z : Extension P => z.fresh.2) ?_
      exact fun i => uniform_arm (il i) (ir i) (ie i) fun z => z.fact.2 i
  | reject =>
    intro W c Γ t h
    exact .absurd h
  | assertLe a b e ia ib ie =>
    intro W c Γ t h
    let P := fun w (mn : Int × Int) => mn.1 ≤ mn.2 ∧
      (gen inv false (Γ w) a (.int mn.1)).Holds ∧
      (gen inv false (Γ w) b (.int mn.2)).Holds ∧ (gen inv false (Γ w) e (t w)).Holds
    refine .hide P ?_ ?_
    · intro w
      obtain ⟨m,n,ok⟩ := h w
      exact ⟨(m,n), ok⟩
    · exact .assertLe (fun z : Extension P => z.fresh.1) (fun z : Extension P => z.fresh.2)
        (ia _ _ _ fun z => z.fact.2.1) (ib _ _ _ fun z => z.fact.2.2.1)
        (fun z => z.fact.1) (ie _ _ _ fun z => z.fact.2.2.2)
  | assertEq a b e ia ib ie =>
    intro W c Γ t h
    let P := fun w u => (gen inv false (Γ w) a u).Holds ∧
      (gen inv false (Γ w) b u).Holds ∧ (gen inv false (Γ w) e (t w)).Holds
    refine .hide P ?_ ?_
    · intro w
      obtain ⟨u, v, eq, rest⟩ := h w
      exact ⟨u, (show u = v from eq).symm ▸ rest⟩
    · exact .assertEq Extension.fresh (ia _ _ _ fun z => z.fact.1)
        (ib _ _ _ fun z => z.fact.2.1) (ie _ _ _ fun z => z.fact.2.2)
  | letIn p rhs e ir ie =>
    intro W c Γ t h
    let P := fun w u => (gen inv false (Γ w) rhs u).Holds ∧
      (clauseGoal inv false (Γ w) p Fin.elim0 Fin.elim0 e
        (fun Δ => gen inv c Δ e) u (t w)).Holds
    refine .hide P h ?_
    refine .letIn Extension.fresh (ir _ _ _ fun z => z.fact.1) ?_
    exact uniform_arm (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) ie fun z => z.fact.2
  | letRec x σ rhs e ir ie =>
    intro W c Γ t h
    by_cases inhabited : Nonempty W
    · obtain ⟨w⟩ := inhabited
      simp only [gen, Holds] at h
      refine .letRec (h w).1 (h w).2.2.1 ?_ ?_
      · exact ir _ _ _ fun z => (h z.base).2.1 z.fresh z.fact
      · exact ie _ _ _ fun z => (h z).2.2.2
    · exact .absurd fun w => inhabited ⟨w⟩

end InvarGenT.Context

namespace InvarGenT.Context
open Formula

variable {inv : Invariant} {W : Type} {Γ : Context W} {c : Bool} {t : Family W} {e : Expr}

/-- The two directions have different proofs. Reconstruction proceeds on
    the term and extends the context at each hidden type. Realization
    proceeds on the derivation and chooses a lift only at Hide. -/
theorem reduction : Derives inv c Γ e t ↔ ∀ w, (gen inv c (Γ w) e (t w)).Holds :=
  ⟨fun d w => (gen_iff ..).mpr (d.realize w), reconstruct inv e c Γ t⟩

def Under (inv : Invariant) (C : W → Prop) (c : Bool) (Γ : Context W) (e : Expr)
    (t : Family W) :=
  Derives inv c (fun w : Subtype C => Γ w.val) e (fun w => t w.val)

/-- The generated formula itself suffices as the ambient constraint. -/
theorem correctness (inv : Invariant) (c : Bool) (Γ : Context W) (e : Expr) (t : Family W) :
    Under inv (fun w => (gen inv c (Γ w) e (t w)).Holds) c Γ e t :=
  reduction.mpr fun w => w.property

theorem Under.iff {C : W → Prop} :
    Under inv C c Γ e t ↔ ∀ w, C w → (gen inv c (Γ w) e (t w)).Holds :=
  ⟨fun d w h => reduction.mp d ⟨w,h⟩, fun h => reduction.mpr fun w => h w.val w.property⟩

theorem Under.weaken {C D : W → Prop} (d : Under inv D c Γ e t)
    (entails : ∀ w, C w → D w) : Under inv C c Γ e t :=
  Under.iff.mpr fun w h => Under.iff.mp d w (entails w h)

theorem Under.disjoin {C D : W → Prop}
    (left : Under inv C c Γ e t) (right : Under inv D c Γ e t) :
    Under inv (fun w => C w ∨ D w) c Γ e t :=
  Under.iff.mpr fun w h => h.elim (Under.iff.mp left w) (Under.iff.mp right w)

end InvarGenT.Context
