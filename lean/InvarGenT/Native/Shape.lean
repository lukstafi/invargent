import InvarGenT.Native.Shadow

namespace InvarGenT.Native.Config

/-- In an application the value restriction inspects a literal
    abstraction and the guards and bodies under it. -/
private def head : Expr → Prop
  | .abs _ _ l r b => ∀ i, (∀ j, (l i j).Value ∧ (r i j).Value) ∧ (b i).Value
  | _ => False

private theorem head_iff (f e : Expr) :
    Expr.Value (.app f e) ↔ e.Value ∧ head f := by
  cases f <;> simp [Expr.Value,head]

private theorem next (x : Option Name) :
    ∃ y, ∀ z, y = some z ↔ x = some z ∧ ¬ Pat.names z (.bind 0) := by
  by_cases h : x = some 0
  · exact ⟨none, by simp [h,Pat.names,eq_comm]⟩
  · refine ⟨x, ?_⟩
    intro z
    exact ⟨fun e => ⟨e,fun hz => h (e.trans (congrArg some hz))⟩,And.left⟩

private theorem shape (s : Config) (e : Expr) :
    ((s.shadow e).Value ↔ e.Value) ∧
    (∀ x, (s.shadow e).RecValue x ↔ e.RecValue x) ∧
    (head (s.shadow e) ↔ head e) := by
  induction e with
  | app f a ih jh =>
    rw [shadow,head_iff,head_iff,jh.1,ih.2.2]
    simp [Expr.RecValue,head]
  | add a b ih jh =>
    simp only [shadow, check]
    split <;> simp [bounded,Expr.Value,Expr.RecValue,head,ih.1,jh.1]
    exact fun x _ _ => next x
  | scale k a ih =>
    simp only [shadow, check]
    split <;> simp [bounded,Expr.Value,Expr.RecValue,head,ih.1]
    exact fun x _ => next x
  | abs _ _ _ _ _ il ir ib =>
    simp only [shadow,Expr.Value,Expr.RecValue,head]
    have l := fun i j => (il i j).1
    have r := fun i j => (ir i j).1
    have b := fun i => (ib i).1
    simp [l,r,b]
  | ctor _ _ ih =>
    have args := fun i => (ih i).1
    simp [shadow,Expr.Value,Expr.RecValue,head,args]
  | letIn _ _ _ i j =>
    simp [shadow,Expr.Value,Expr.RecValue,head,i.1,j.1,j.2.1]
  | letRec _ _ _ _ i j =>
    simp [shadow,Expr.Value,Expr.RecValue,head,i.2.1,j.1,j.2.1]
  | var | lit | reject | assertLe | assertEq =>
    simp [shadow,Expr.Value,Expr.RecValue,head]

@[simp] theorem value_iff (s : Config) (e : Expr) :
    (s.shadow e).Value ↔ e.Value := (shape s e).1

@[simp] theorem recursive_iff (s : Config) (e : Expr) (x : Option Name) :
    (s.shadow e).RecValue x ↔ e.RecValue x := (shape s e).2.1 x

@[simp] theorem generalizable_iff (s : Config) (e : Expr) (σ : Scheme) (exports : Exports) :
    Generalizable (s.shadow e) σ exports ↔ Generalizable e σ exports := by
  simp [Generalizable]

@[simp] theorem reject_iff (s : Config) (e : Expr) : s.shadow e = .reject ↔ e = .reject := by
  cases e <;> simp [shadow,check,bounded] <;> split <;> simp

end InvarGenT.Native.Config
