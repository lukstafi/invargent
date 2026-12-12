import InvarGenT.Symbolic.Alias
import InvarGenT.Symbolic.Fresh

namespace InvarGenT.Symbolic

/-- A single interpreted sort. A world may constrain the assignments
    to the declared constants, for instance by a partial order. -/
structure SortModel where
  V : Type
  [eqValue : DecidableEq V]
  base : V
  World : Type
  coord : World → Nat → V
  Op : Type
  [eqOp : DecidableEq Op]
  op : Op → V → V → V
  le : V → V → Prop
  antisymm : ∀ x y, le x y → le y x → x = y
  refl : ∀ x, le x x

namespace SortModel
attribute [instance] eqValue eqOp
variable {M : SortModel}

inductive Term (M : SortModel) where
  | var (x : Name)
  | lit (v : M.V)
  | const (c : Nat)
  | app (f : M.Op) (l r : Term M)
deriving DecidableEq

namespace Term

def eval (w : M.World) (ρ : Name → M.V) : Term M → M.V
  | .var x => ρ x
  | .lit v => v
  | .const c => M.coord w c
  | .app f l r => M.op f (l.eval w ρ) (r.eval w ρ)

def reads : Term M → List Name
  | .var x => [x]
  | .app _ l r => l.reads ++ r.reads
  | _ => []

def coords : Term M → List Nat
  | .const c => [c]
  | .app _ l r => l.coords ++ r.coords
  | _ => []

theorem local_eval (w : M.World) (ρ τ : Name → M.V) (t : Term M)
    (ok : ∀ x ∈ t.reads, ρ x = τ x) : t.eval w ρ = t.eval w τ := by
  induction t with
  | var x => exact ok x (.head _)
  | app f l r ih jh =>
    rw [eval,eval,ih (fun x m => ok _ (List.mem_append_left _ m)),
      jh (fun x m => ok _ (List.mem_append_right _ m))]
  | _ => rfl

theorem stable (w v : M.World) (ρ : Name → M.V) (t : Term M) (ok : t.coords = []) :
    t.eval w ρ = t.eval v ρ := by
  induction t <;> simp_all [eval,coords]

def subst (x : Name) (t : Term M) : Term M → Term M
  | .var y => if y = x then t else .var y
  | .app f l r => .app f (Term.subst x t l) (Term.subst x t r)
  | s => s

theorem subst_eval (w : M.World) (ρ : Name → M.V) (x : Name) (t s : Term M) :
    (Term.subst x t s).eval w ρ = s.eval w (fun y => if y = x then t.eval w ρ else ρ y) := by
  induction s with
  | var y => by_cases h : y = x <;> simp [subst,eval,h]
  | app => simp_all [subst,eval]
  | _ => rfl

end Term

inductive Test (M : SortModel) where
  | eq (l r : Term M)
  | le (l r : Term M)
deriving DecidableEq

namespace Test

def holds (w : M.World) (ρ : Name → M.V) : Test M → Prop
  | .eq l r => l.eval w ρ = r.eval w ρ
  | .le l r => M.le (l.eval w ρ) (r.eval w ρ)

def reads : Test M → List Name
  | .eq l r | .le l r => l.reads ++ r.reads

def fixed : Test M → Bool
  | .eq l r | .le l r => l.coords.isEmpty && r.coords.isEmpty

def subst (x : Name) (t : Term M) : Test M → Test M
  | .eq l r => .eq (Term.subst x t l) (Term.subst x t r)
  | .le l r => .le (Term.subst x t l) (Term.subst x t r)

end Test

def language (M : SortModel) : Language where
  Val _ := M.V
  base _ := M.base
  World := M.World
  Atom := Test M
  reads := Test.reads
  holds := Test.holds
  local_atom w ρ τ a ok := by
    cases a with
    | eq l r | le l r =>
      simp only [Test.reads,List.forall_mem_append] at ok
      rw [Test.holds,Test.holds,l.local_eval w ρ τ ok.1,r.local_eval w ρ τ ok.2]

def constants (M : SortModel) : Constants M.language where
  stable := Test.fixed
  sound a yes w v ρ := by
    cases a with
    | eq l r | le l r =>
      simp [Test.fixed] at yes
      simp only [language,Test.holds,l.stable w v ρ yes.1,r.stable w v ρ yes.2]

def binding (x : Name) (t : Term M) : Binding M.language where
  name := x
  reads := t.reads
  value w ρ := t.eval w ρ
  depends w ρ τ ok := t.local_eval w ρ τ ok
  equation := Test.eq (.var x) t
  defines _ _ := Iff.rfl

theorem put_eq (x : Name) (t : Term M) (w : M.World) (ρ : Values M.language) :
    (binding x t).put w ρ = fun y => if y = x then t.eval w ρ else ρ y := by
  funext y
  by_cases h : y = x
  · subst y; simp [Binding.put,binding]
  · simp [Binding.put,binding,h]

def replace (x : Name) (t : Term M) : Replace (binding x t) where
  atom a := some (Test.subst x t a)
  sound a c eq w ρ := by
    cases eq
    rw [put_eq]
    cases a <;> simp [language,Test.subst,Test.holds,Term.subst_eval]
  stable := t.coords.isEmpty
  fixed ok w v ρ := t.stable w v ρ (List.isEmpty_iff.mp ok)

end SortModel
end InvarGenT.Symbolic
