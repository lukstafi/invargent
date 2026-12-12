import InvarGenT.Progress.Cycles

namespace InvarGenT.Progress.Inventory

inductive Entry where
  | block (k : Ctor)
  | fn (e : Expr)

def every {n : Nat} (f : Fin n → List Entry) :=
  (List.ofFn fun i : Fin n => i).flatMap f

def pattern : Pat → List Entry
  | .wild | .bind _ => []
  | .both p q => pattern p ++ pattern q
  | .ctor k args => .block k :: every fun i => pattern (args i)

/-- Collect the declarations inspected or allocated by the syntax,
    including the bodies of closures in constructor fields. -/
def expr : Expr → List Entry
  | .var _ | .lit _ | .reject => []
  | .add a b | .app a b => expr a ++ expr b
  | .scale _ a => expr a
  | .ctor k args => .block k :: every fun i => expr (args i)
  | .abs p m l r e => .fn (.abs p m l r e) :: every fun i =>
      pattern (p i) ++ (every fun j => expr (l i j)) ++ (every fun j => expr (r i j))
        ++ expr (e i)
  | .assertLe a b e | .assertEq a b e => expr a ++ expr b ++ expr e
  | .letIn p rhs e => pattern p ++ expr rhs ++ expr e
  | .letRec _ _ rhs e => expr rhs ++ expr e

def item : Item → List Entry
  | .prim .. => []
  | .define p _ rhs _ => pattern p ++ expr rhs
  | .recursive _ _ rhs tests => expr rhs ++ tests.flatMap expr

def any : Scope := ⟨fun _ => True,fun _ => True⟩

def known (s : Scope) : Entry → Prop
  | .block k => s.ctor k
  | .fn e => s.fn e

def ready (s : Scope) : Entry → Prop
  | .block _ => True
  | .fn e => s.admits e

variable {s : Scope}

theorem each_iff {n} (xs : Fin n → List Entry) (P : Entry → Prop) :
    (∀ x ∈ every xs, P x) ↔ ∀ i, ∀ x ∈ xs i, P x := by
  rw [every,List.forall_mem_flatMap]
  have all (i : Fin n) : i ∈ List.ofFn (fun i : Fin n => i) := List.mem_ofFn.mpr ⟨i,rfl⟩
  simp only [all,forall_const]

theorem pattern_ok {p : Pat} (h : ∀ x ∈ pattern p, known s x) : s.pattern p := by
  induction p with
  | wild | bind => trivial
  | both _ _ l r =>
    rw [pattern,List.forall_mem_append] at h
    exact ⟨l h.1,r h.2⟩
  | ctor k ps ih =>
    rw [pattern,List.forall_mem_cons,each_iff] at h
    exact ⟨h.1,fun i => ih i (h.2 i)⟩

theorem admit {e} (shape : any.admits e) (h : ∀ x ∈ expr e, known s x) :
    s.admits e := by
  induction e with
  | var | lit | reject => trivial
  | add _ _ l r | app _ _ l r =>
    rw [expr,List.forall_mem_append] at h
    exact ⟨l shape.1 h.1,r shape.2 h.2⟩
  | scale _ _ ih => exact ih shape h
  | ctor k args ih =>
    rw [expr,List.forall_mem_cons,each_iff] at h
    exact ⟨h.1,fun i => ih i (shape.2 i) (h.2 i)⟩
  | abs p m l r e il ir ie =>
    simp only [expr,List.forall_mem_cons,each_iff,List.forall_mem_append] at h
    refine ⟨h.1,fun i => ?_⟩
    obtain ⟨⟨⟨pat,left⟩,right⟩,body⟩ := h.2 i
    obtain ⟨_,a,b,c⟩ := shape.2 i
    exact ⟨pattern_ok pat,fun j => il i j (a j) (left j),fun j => ir i j (b j) (right j),
      ie i c body⟩
  | assertLe _ _ _ l r b | assertEq _ _ _ l r b =>
    simp only [expr,List.forall_mem_append] at h
    exact ⟨l shape.1 h.1.1,r shape.2.1 h.1.2,b shape.2.2 h.2⟩
  | letIn _ _ _ l r =>
    simp only [expr,List.forall_mem_append] at h
    exact ⟨pattern_ok h.1.1,l shape.2.1 h.1.2,r shape.2.2 h.2⟩
  | letRec _ _ _ _ l r =>
    rw [expr,List.forall_mem_append] at h
    exact ⟨shape.1,l shape.2.1 h.1,r shape.2.2 h.2⟩

theorem pattern_ready (s : Scope) (p : Pat) : ∀ x ∈ pattern p, ready s x := by
  induction p with
  | bind | wild => simp [pattern]
  | both _ _ i j => rw [pattern,List.forall_mem_append]; exact ⟨i,j⟩
  | ctor _ _ i => rw [pattern,List.forall_mem_cons,each_iff]; exact ⟨trivial,i⟩

theorem expr_ready {e} (h : s.admits e) : ∀ x ∈ expr e, ready s x := by
  induction e with
  | var | lit | reject => simp [expr]
  | add _ _ l r | app _ _ l r =>
    rw [expr,List.forall_mem_append]
    exact ⟨l h.1,r h.2⟩
  | scale _ _ ih => exact ih h
  | ctor _ _ ih =>
    rw [expr,List.forall_mem_cons,each_iff]
    exact ⟨trivial,fun i => ih i (h.2 i)⟩
  | abs p m l r e il ir ie =>
    simp only [expr,List.forall_mem_cons,each_iff,List.forall_mem_append]
    refine ⟨h,fun i => ?_⟩
    obtain ⟨_,a,b,c⟩ := h.2 i
    exact ⟨⟨⟨pattern_ready s _,fun j => il i j (a j)⟩,fun j => ir i j (b j)⟩,ie i c⟩
  | assertLe _ _ _ l r b | assertEq _ _ _ l r b =>
    simp only [expr,List.forall_mem_append]
    exact ⟨⟨l h.1,r h.2.1⟩,b h.2.2⟩
  | letIn _ _ _ l r =>
    simp only [expr,List.forall_mem_append]
    exact ⟨⟨pattern_ready s _,l h.2.1⟩,r h.2.2⟩
  | letRec _ _ _ _ l r =>
    rw [expr,List.forall_mem_append]
    exact ⟨l h.2.1,r h.2.2⟩

end InvarGenT.Progress.Inventory
