import JCA.Thesis.Compile

/- The exceptional type carrier with one constructor. Inhabitation forces
   the constructor to have zero type children. The carrier is exactly
   the product of its side argument sorts. -/
namespace JCA.Thesis
variable {S K X : Type} {F : Signature S K} {Y V : S → Type} {L : Language S}

structure Flat (F : Signature S K) where
  head : K
  only : ∀ k, k = head
  flat : F.rank head = 0

theorem Ty.bottom (t : Ty F V) : ∃ k, F.rank k = 0 := by
  induction t with
  | node k _ args ih =>
    by_cases h : F.rank k = 0
    · exact ⟨k,h⟩
    · exact ih ⟨0,by omega⟩

theorem Ty.cases_of_inhabited (t : Ty F V) (init : ∀ s, V s) :
    Ty.Diverse F V ∨ Nonempty (Flat F) := by
  obtain ⟨k,hk⟩ := t.bottom
  by_cases all : ∀ j, j = k
  · exact .inr ⟨k,all,hk⟩
  · left
    apply Classical.byContradiction
    intro notMany
    apply all
    intro j
    apply Classical.byContradiction
    intro ne
    exact notMany ⟨.node j (fun i => init _) (fun _ => t),
      .node k (fun i => init _) (fun _ => t),ne⟩

namespace Flat
variable (d : Flat F)

abbrev Field := Fin (F.arity d.head)
abbrev sort (j : d.Field) := F.sort d.head j
abbrev Product (V : S → Type) := (j : d.Field) → V (d.sort j)

def fields : Ty F V → d.Product V
  | .node k idx _ => show (j : Fin (F.arity d.head)) → V (F.sort d.head j) from (d.only k) ▸ idx

def make (idx : d.Product V) : Ty F V :=
  .node d.head idx (fun i => (Nat.not_lt_zero i.val (d.flat ▸ i.isLt)).elim)

@[simp] theorem fields_make (idx : d.Product V) : d.fields (d.make idx) = idx := rfl

@[simp] theorem make_fields (t : Ty F V) : d.make (d.fields t) = t := by
  cases t with
  | node k idx args =>
    have eq := d.only k
    subst k
    unfold make fields
    congr 1
    funext i
    exact (Nat.not_lt_zero i.val (d.flat ▸ i.isLt)).elim

theorem ext {u v : Ty F V} (same : ∀ j, d.fields u j = d.fields v j) : u = v :=
  (d.make_fields u).symm.trans
    ((congrArg d.make (funext same)).trans (d.make_fields v))

abbrev At (s : S) := {j : d.Field // d.sort j = s}
abbrev Names (X : Type) (Y : S → Type) (s : S) := Y s ⊕ (X × d.At s)

def extract {s : S} (t : Ty F V) (j : d.At s) : V s :=
  j.property ▸ d.fields t j.val

def pack (r : Row F V X Y) : Family (d.Names X Y) V :=
  fun s => Sum.elim (r.side s) (fun p => d.extract (r.types p.1) p.2)

def unpack (r : Family (d.Names X Y) V) : Row F V X Y where
  types x := d.make fun j => r (d.sort j) (.inr (x,⟨j,rfl⟩))
  side s y := r s (.inl y)

@[simp] theorem unpack_pack (r : Row F V X Y) : d.unpack (d.pack r) = r := by
  obtain ⟨types,side⟩ := r
  change Row.mk (fun x => d.make (d.fields (types x))) side = _
  simp

@[simp] theorem pack_unpack (r : Family (d.Names X Y) V) : d.pack (d.unpack r) = r := by
  funext s
  apply funext
  rintro (y | ⟨x,⟨j,h⟩⟩)
  · rfl
  · subst s; rfl

def rename {s : S} (y : Y s) : Expr L (d.Names X Y) s := .var (.inl y)

def expand : TypeExpr F L X Y → d.Product (Expr L (d.Names X Y))
  | .hole x => fun j => .var (.inr (x,⟨j,rfl⟩))
  | .node k idx _ =>
    let a : (j : Fin (F.arity d.head)) → Expr L Y (F.sort d.head j) := (d.only k) ▸ idx
    fun j => (a j).subst d.rename

theorem expand_eval (M : Model L V) (r : Row F V X Y) (t : TypeExpr F L X Y)
    (j : d.Field) :
    (d.expand t j).eval M (d.pack r _) =
      d.fields (t.eval (readSide M.read r.side) r.types) j := by
  cases t with
  | hole => rfl
  | node k idx args =>
    have eq := d.only k
    subst k
    exact Expr.eval_subst M _ _ _

def expose (D : Formula F L X Y) : Guards (Expr L (d.Names X Y)) :=
  D.types.flatMap fun e =>
    List.ofFn fun j => ⟨d.sort j,d.expand e.1 j,d.expand e.2 j⟩

theorem expose_iff (M : Model L V) (r : Row F V X Y) (D : Formula F L X Y) :
    (d.expose D).Holds (readSide M.read (d.pack r)) ↔
      D.types.Holds (readSide M.read r.side) r.types := by
  constructor
  · intro h e mem
    apply d.ext
    intro j
    rw [← d.expand_eval,← d.expand_eval]
    exact h ⟨d.sort j,d.expand e.1 j,d.expand e.2 j⟩
      (List.mem_flatMap.mpr ⟨e,mem,List.mem_ofFn.mpr ⟨j,rfl⟩⟩)
  · intro h i mem
    obtain ⟨e,m,g⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp g
    exact (d.expand_eval M r e.1 j).trans
      ((congrFun (congrArg d.fields (h e m)) j).trans (d.expand_eval M r e.2 j).symm)

variable [DecidableEq S]

def purePart (D : Formula F L X Y) (s : S) : Pure L (d.Names X Y) s :=
  ((D.filterMap (Formula.extract s)).map (Atom.subst d.rename)) ++
    Formula.equalities s (d.expose D)

theorem holds_pack (M : Model L V) (r : Row F V X Y) (D : Formula F L X Y) :
    (∀ s, (d.purePart D s).Holds M (d.pack r s)) ↔ D.Holds M r := by
  rw [← Formula.matrix_iff,Matrix.Holds]
  have eq (s : S) : (d.purePart D s).Holds M (d.pack r s) ↔
      (D.matrix M).side s (r.side s) ∧
      (d.expose D).At s (M.read s (d.pack r s)) := by
    rw [purePart,Pure.holds_append,Pure.holds_subst,Formula.extract_iff,
      Formula.equalities_iff]
    rfl
  rw [show (D.matrix M).types = D.types from rfl,← d.expose_iff,Guards.holds_iff]
  exact ⟨fun h => ⟨fun s => ((eq s).mp (h s)).2,fun s => ((eq s).mp (h s)).1⟩,
    fun h s => (eq s).mpr ⟨h.2 s,h.1 s⟩⟩

theorem holds_unpack (M : Model L V) (r : Family (d.Names X Y) V)
    (D : Formula F L X Y) :
    (∀ s, (d.purePart D s).Holds M (r s)) ↔ D.Holds M (d.unpack r) := by
  simpa using d.holds_pack M (d.unpack r) D

end Flat
end JCA.Thesis
