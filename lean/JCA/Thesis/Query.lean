import JCA.Thesis.Addresses
import JCA.Thesis.Language

/- The questions sent to side abducers have finite, single-sort syntax.
   Their construction does not take interpretations or valuations. -/
namespace JCA.Thesis

variable {S K X : Type} {F : Signature S K} {L : Language S}
    {Y Z V : S → Type} {s : S}

structure Scope (X : Type) (Y : S → Type) where
  q : Prefix X Y
  types : List X
  side : (s : S) → List (Y s)
  allTypes : ∀ x, x ∈ types
  allSide : ∀ s y, y ∈ side s
  typeDec : DecidablePred q.types.input
  sideDec : ∀ s, DecidablePred (q.side s).input

abbrev Pure (L : Language S) (Y : S → Type) (s : S) := List (Atom L Y s)

structure Query (L : Language S) (s : S) where
  names : S → Type
  vars : List (names s)
  cover : ∀ y, y ∈ vars
  q : Schedule (names s)
  dec : DecidablePred q.input
  linear : ∀ {x y}, q.time x = q.time y → x = y
  premise : Pure L names s
  conclusion : Pure L names s
  shape : premise = [] ∨ ∀ i, q.input i

abbrev Batch (L : Language S) := (s : S) → Query L s

variable (M : Model L V)

def Pure.Holds (a : Pure L Y s) (r : Y s → V s) := ∀ t ∈ a, t.Holds M r

def Query.Positive (c : Query L s) :=
  ∃ R, c.q.Answer (Pure.Holds M c.premise) (Pure.Holds M c.conclusion) R

def Batch.Positive (b : Batch L) := ∀ s, (b s).Positive M

theorem Pure.holds_append {a b : Pure L Y s} {r : Y s → V s} :
    Pure.Holds M (a ++ b) r ↔ a.Holds M r ∧ b.Holds M r := by
  simp only [Holds,List.mem_append]
  exact ⟨fun h => ⟨fun i m => h i (.inl m),fun i m => h i (.inr m)⟩,
    fun h i m => m.elim (h.1 i) (h.2 i)⟩

theorem Pure.holds_subst {a : Pure L Y s} {σ : Y s → Expr L Z s} {r : Z s → V s} :
    Pure.Holds M (a.map (Atom.subst σ)) r ↔ a.Holds M (fun x => (σ x).eval M r) := by
  simp only [Holds,List.forall_mem_map,Atom.holds_subst]

namespace Formula
variable [DecidableEq S]

def extract (s : S) : Conjunct F L X Y → Option (Atom L Y s)
  | .types .. => none
  | .side t a => if h : t = s then some (h ▸ a) else none

def equalities (s : S) (g : Guards (Expr L Y)) : Pure L Y s :=
  g.filterMap fun i =>
    if h : i.1 = s then some (h ▸ (Atom.eq i.2.1 i.2.2)) else none

def purePart (A : Formula F L X Y) (g : Guards (Expr L Y)) (s : S) : Pure L Y s :=
  A.filterMap (extract s) ++ equalities s g

theorem extract_iff {A : Formula F L X Y} {r : Y s → V s} :
    Pure.Holds M (A.filterMap (extract s)) r ↔ (A.matrix M).side s r := by
  constructor
  · intro h a mem
    exact h a (List.mem_filterMap.mpr ⟨.side s a,mem,by simp [extract]⟩)
  · intro h a mem
    obtain ⟨z,m,e⟩ := List.mem_filterMap.mp mem
    cases z with
    | types => contradiction
    | side t b =>
      rw [extract] at e
      split at e
      · rename_i eq
        subst t
        cases e
        exact h b m
      · contradiction

theorem equalities_iff {g : Guards (Expr L Y)} {r : Y s → V s} :
    Pure.Holds M (equalities s g) r ↔ g.At s (M.read s r) := by
  constructor
  · intro h u v mem
    exact h (.eq u v) (List.mem_filterMap.mpr ⟨⟨s,u,v⟩,mem,by simp⟩)
  · intro h a mem
    obtain ⟨⟨t,u,v⟩,m,e⟩ := List.mem_filterMap.mp mem
    split at e
    · rename_i eq
      change t = s at eq
      subst t
      cases e
      exact h u v m
    · contradiction

theorem purePart_iff {A : Formula F L X Y} {g : Guards (Expr L Y)} {r : Y s → V s} :
    (A.purePart g s).Holds M r ↔ ((A.matrix M).side.withGuards M.read g) s r := by
  rw [purePart,Pure.holds_append,extract_iff,equalities_iff]
  rfl

end Formula

namespace Clock

def decEq (q : Clock X) : DecidableEq X :=
  fun x y => if h : q.time x = q.time y then .isTrue (q.distinct h)
    else .isFalse (fun e => h (congrArg q.time e))

end Clock

namespace Scope
variable (c : Scope X Y)

/-- A guard and consequence use the original names only. -/
def strictCall (s : S) (D C : Pure L Y s) : Query L s := by
  letI : DecidableEq (Y s) := (c.q.side s).decEq
  let q := Schedule.universal (Y s)
  letI : DecidablePred q.input := fun _ => .isTrue trivial
  exact ⟨Y,c.side s,c.allSide s,q.linear (c.side s),inferInstanceAs (DecidablePred q.input),
    fun {_ _} h => q.distinct (c.allSide s) h,D,C,.inr (fun _ => trivial)⟩

theorem strictCall_iff {D C : Pure L Y s} :
    (c.strictCall s D C).Positive M ↔ Live (D.Holds M) (C.Holds M) := by
  letI : DecidableEq (Y s) := (c.q.side s).decEq
  let q := Schedule.universal (Y s)
  letI : DecidablePred q.input := fun _ => .isTrue trivial
  have eq (R : (Y s → V s) → Prop) :
      (q.linear (c.side s)).Answer (D.Holds M) (C.Holds M) R ↔
        q.Answer (D.Holds M) (C.Holds M) R :=
    and_congr (q.linear_iff (c.allSide s) R).symm Iff.rfl
  exact (exists_congr eq).trans (Schedule.strict _ _).symm

end Scope
end JCA.Thesis

namespace JCA.Thesis.Scope

variable {S K X : Type} {F : Signature S K} {L : Language S}
    {Y V : S → Type} [DecidableEq S] (M : Model L V)
    (c : Scope X Y) (p : X → TypeExpr F L X Y) (s : S)

local instance typeDecidable : DecidablePred c.q.types.input := c.typeDec

local instance sideDecidable : DecidablePred (Component.schedule c.q p s).input
  | .inl y => c.sideDec s y
  | .inr _ => .isFalse id

local instance moveDecidable : DecidableEq (Component.Move c.q p s) := by
  letI : DecidableEq (Y s) := (c.q.side s).decEq
  exact inferInstanceAs (DecidableEq (Y s ⊕ Frozen c.q p s))

def rename (y : Y s) : Expr L (Component.Move c.q p) s := .var (.inl y)

def freeze (z : Frozen c.q p s) : Atom L (Component.Move c.q p) s :=
  .eq (.var (.inr z)) (z.expr.subst (c.rename p s))

def closedMatrix (A : Pure L Y s) : Pure L (Component.Move c.q p) s :=
  (A.map (Atom.subst (c.rename p s))) ++
    ((Frozen.list c.q p s c.types).map (c.freeze p s))

def closedCall (A : Pure L Y s) : Query L s :=
  let q := Component.schedule c.q p s
  let vars := Component.moves c.q p s c.types (c.side s)
  have all := Component.moves_complete c.q p s c.allTypes (c.allSide s)
  ⟨Component.Move c.q p,vars,all,q.linear vars,sideDecidable c p s,
    fun {_ _} h => q.distinct all h,[],c.closedMatrix p s A,.inl rfl⟩

theorem frozen_iff {r : Component.Move c.q p s → V s} :
    Pure.Holds M ((Frozen.list c.q p s c.types).map (c.freeze p s)) r ↔
      ∀ z : Frozen c.q p s, r (.inr z) = M.read s (fun y => r (.inl y)) z.expr := by
  simp only [Pure.Holds,List.forall_mem_map,freeze,Atom.Holds,Expr.eval_subst,rename,
    Expr.eval,Model.read]
  exact ⟨fun h z => h z (Frozen.list_complete c.q p s c.allTypes z),fun h z _ => h z⟩

theorem closedMatrix_iff {D : Formula F L X Y} {g : Guards (Expr L Y)}
    {r : Component.Move c.q p s → V s} :
    (c.closedMatrix p s (D.purePart g s)).Holds M r ↔
      Component.matrix c.q p M.read ((D.matrix M).side.withGuards M.read g) s r := by
  rw [closedMatrix,Pure.holds_append,Pure.holds_subst,Formula.purePart_iff,c.frozen_iff]
  rfl

theorem closedCall_iff {D : Formula F L X Y} {g : Guards (Expr L Y)} (init : V s) :
    (c.closedCall p s (D.purePart g s)).Positive M ↔
      Nonempty (Component c.q p M.read ((D.matrix M).side.withGuards M.read g) s) := by
  let q := Component.schedule c.q p s
  let vars := Component.moves c.q p s c.types (c.side s)
  have all := Component.moves_complete c.q p s c.allTypes (c.allSide s)
  let C := Component.matrix c.q p M.read ((D.matrix M).side.withGuards M.read g) s
  have matrixEq : Pure.Holds M (c.closedMatrix p s (D.purePart g s)) = C :=
    funext (fun _ => propext (c.closedMatrix_iff M p s))
  have topEq : Pure.Holds M ([] : Pure L (Component.Move c.q p) s) = (fun _ => True) := by
    funext r; simp [Pure.Holds]
  change (∃ R, (q.linear vars).Answer (Pure.Holds M [])
    (Pure.Holds M (c.closedMatrix p s (D.purePart g s))) R) ↔ _
  rw [topEq,matrixEq,← Schedule.closed _ init,← q.linear_iff all]
  exact (Component.game _ _ _ _ _ init).symm

end JCA.Thesis.Scope
