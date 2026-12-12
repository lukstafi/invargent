import JCA.Thesis.Matrix

/- Side terms are first order and single sorted. A constant is an
   application of arity zero. A model can interpret a function or
   predicate in any way, including over an uncountable carrier. -/
namespace JCA.Thesis

structure Language (S : Type) where
  fn : S → Type
  arity : {s : S} → fn s → Nat
  pred : S → Type
  degree : {s : S} → pred s → Nat

variable {S K X : Type} {L : Language S} {Y Z V : S → Type} {s : S} {F : Signature S K}

structure Model (L : Language S) (V : S → Type) where
  op : {s : S} → (g : L.fn s) → (Fin (L.arity g) → V s) → V s
  rel : {s : S} → (p : L.pred s) → (Fin (L.degree p) → V s) → Prop

inductive Expr (L : Language S) (Y : S → Type) (s : S) where
  | var (x : Y s)
  | app (g : L.fn s) (args : Fin (L.arity g) → Expr L Y s)

inductive Atom (L : Language S) (Y : S → Type) (s : S) where
  | eq (u v : Expr L Y s)
  | rel (p : L.pred s) (args : Fin (L.degree p) → Expr L Y s)

abbrev TypeExpr (F : Signature S K) (L : Language S) (X : Type) (Y : S → Type) :=
  Term F (Expr L Y) X

inductive Conjunct (F : Signature S K) (L : Language S) (X : Type) (Y : S → Type) where
  | types (u v : TypeExpr F L X Y)
  | side (s : S) (a : Atom L Y s)

abbrev Formula (F : Signature S K) (L : Language S) (X : Type) (Y : S → Type) :=
  List (Conjunct F L X Y)

variable (M : Model L V)

def Expr.eval (r : Y s → V s) : Expr L Y s → V s
  | .var x => r x
  | .app g args => M.op g (fun j => eval r (args j))

def Model.read : Sem Y (Expr L Y) V := fun _ => Expr.eval M

def Atom.Holds (r : Y s → V s) : Atom L Y s → Prop
  | .eq u v => u.eval M r = v.eval M r
  | .rel p args => M.rel p (fun j => (args j).eval M r)

def Conjunct.Holds (r : Row F V X Y) : Conjunct F L X Y → Prop
  | .types u v =>
    u.eval (readSide M.read r.side) r.types = v.eval (readSide M.read r.side) r.types
  | .side s a => a.Holds M (r.side s)

def Formula.Holds (A : Formula F L X Y) (r : Row F V X Y) :=
  ∀ a ∈ A, a.Holds M r

theorem Formula.append {A B : Formula F L X Y} {r : Row F V X Y} :
    Formula.Holds M (A ++ B) r ↔ A.Holds M r ∧ B.Holds M r := by
  simp only [Holds,List.mem_append]
  exact ⟨fun h => ⟨fun a m => h a (.inl m),fun a m => h a (.inr m)⟩,
    fun h a m => m.elim (h.1 a) (h.2 a)⟩

def Conjunct.types? : Conjunct F L X Y → Option (TypeExpr F L X Y × TypeExpr F L X Y)
  | .types u v => some (u,v)
  | .side .. => none

def Formula.matrix (A : Formula F L X Y) : Matrix F (Expr L Y) Y V X :=
  ⟨A.filterMap Conjunct.types?,fun s r => ∀ a, .side s a ∈ A → a.Holds M r⟩

theorem Formula.matrix_iff {A : Formula F L X Y} {r : Row F V X Y} :
    (A.matrix M).Holds M.read r ↔ A.Holds M r := by
  constructor
  · rintro ⟨types,side⟩ (⟨u,v⟩ | ⟨s,a⟩) mem
    · exact types (u,v) (List.mem_filterMap.mpr ⟨.types u v,mem,rfl⟩)
    · exact side s a mem
  · intro hold
    refine ⟨?_,fun s a mem => hold (.side s a) mem⟩
    intro e mem
    obtain ⟨c,m,h⟩ := List.mem_filterMap.mp mem
    cases c with
    | types u v => cases h; exact hold (.types u v) m
    | side => contradiction

def Expr.subst (σ : Y s → Expr L Z s) : Expr L Y s → Expr L Z s
  | .var x => σ x
  | .app g args => .app g (fun j => subst σ (args j))

def Atom.subst (σ : Y s → Expr L Z s) : Atom L Y s → Atom L Z s
  | .eq u v => .eq (u.subst σ) (v.subst σ)
  | .rel p args => .rel p (fun j => (args j).subst σ)

theorem Expr.eval_subst (σ : Y s → Expr L Z s) (r : Z s → V s) (e : Expr L Y s) :
    (e.subst σ).eval M r = e.eval M (fun x => (σ x).eval M r) := by
  induction e <;> simp_all [subst,eval]

theorem Atom.holds_subst (σ : Y s → Expr L Z s) (r : Z s → V s) (a : Atom L Y s) :
    (a.subst σ).Holds M r ↔ a.Holds M (fun x => (σ x).eval M r) := by
  cases a <;> simp [subst,Holds,Expr.eval_subst]

/-- One simultaneous tuple for the entire candidate. The names outside
    its chosen domain receive the identity substitution. -/
structure Witness (F : Signature S K) (L : Language S) (X : Type) (Y : S → Type) where
  types : X → TypeExpr F L X Y
  side : Family Y (Expr L Y)

namespace Witness
variable (w : Witness F L X Y)

def subst : Conjunct F L X Y → Conjunct F L X Y
  | .types u v =>
    .types (u.subst (fun s => Expr.subst (w.side s)) w.types)
      (v.subst (fun s => Expr.subst (w.side s)) w.types)
  | .side s a => .side s (a.subst (w.side s))

def act (r : Row F V X Y) : Row F V X Y where
  types x := (w.types x).eval (readSide M.read r.side) r.types
  side s y := (w.side s y).eval M (r.side s)

theorem read_act (r : Row F V X Y) :
    readSide M.read (w.act M r).side =
      fun s e => readSide M.read r.side s (e.subst (w.side s)) := by
  funext s e
  exact (Expr.eval_subst M _ _ _).symm

theorem holds_subst (r : Row F V X Y) (a : Conjunct F L X Y) :
    (w.subst a).Holds M r ↔ a.Holds M (w.act M r) := by
  cases a with
  | types u v => simp only [subst,Conjunct.Holds,Term.eval_subst,read_act]; rfl
  | side s a => exact Atom.holds_subst M _ _ _

theorem apply_all (r : Row F V X Y) (A : Formula F L X Y) :
    Formula.Holds M (A.map w.subst) r ↔ A.Holds M (w.act M r) := by
  simp only [Formula.Holds,List.forall_mem_map,holds_subst]

end Witness
end JCA.Thesis
