import InvarGenT.Rational.TypedFilter
import InvarGenT.Rational.Controls

namespace InvarGenT.Rational.Hidden
open Controls

inductive Tag where
  | unit
  | box
  | arrow

/-- Include the recursive function constructor from Smt.declare_types. -/
def boxes : Signature where
  Tag := Tag
  args k := match k with | .arrow => 2 | _ => 0
  fields k := match k with | .box => 1 | _ => 0
  bound := 2
  args_le k := by cases k <;> decide
  fields_le k := by cases k <;> decide
  base := .unit
  nullary := rfl

abbrev Ty := TypeTerm boxes Unit 1

def unit : Ty := .node (.fixed boxes Unit Tag.unit) Fin.elim0 Fin.elim0
def box : Ty := .node (.fixed boxes Unit Tag.box) (fun _ => x) Fin.elim0
def t : Ty := .var 0

def fn : TypeTerm boxes Unit 3 :=
  .node (.fixed boxes Unit Tag.arrow) Fin.elim0 (fun i => if i.val = 0 then .var 0 else .var 1)

def notArrow : Typed boxes Unit 1 :=
  .allTree (.allTree (.neg (.eq noneInt (.var 2) fn)))

/-- ∃t. t ≠ Unit ∧ (∀u v. t ≠ Fun(u,v)) ∧ (∀x. t = Box(x) → P(x)).
    The only direct numeric binder in the goal is universal. -/
def hidden (p : Query Unit) : Typed boxes Unit 0 :=
  .someTree (.both (.both (.neg (.eq noneInt t unit)) notArrow)
    (.allNum (.imp (.eq noneInt t box) (.numeric p))))

def plain (M : Numbers) : Tree boxes M.toAxis := .node Tag.unit Fin.elim0 Fin.elim0
def value (M : Numbers) (v : M.V) : Tree boxes M.toAxis := .node Tag.box (fun _ => v) Fin.elim0

def arrow (M : Numbers) (u v : Tree boxes M.toAxis) : Tree boxes M.toAxis :=
  .node Tag.arrow Fin.elim0 (fun i => if i.val = 0 then u else v)

theorem arrow_iff (M : Numbers) (a : Tree boxes M.toAxis) (ts : List (Tree boxes M.toAxis))
    (vs : List M.V) : notArrow.holds M (a :: ts) vs () ↔ ∀ v u, a ≠ arrow M u v := by
  have same (u v : Tree boxes M.toAxis) :
      fn.eval M () (noneInt ()) (Typed.roots (u::v::a::ts)) vs = arrow M u v := by
    refine Tree.ext ?_ ?_ ?_
    · rfl
    · intro i h; exact (Nat.not_lt_zero i h).elim
    · intro i h
      change i < 2 at h
      rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> rfl
  simp [notArrow,Typed.allTree,Typed.holds,same,Ne]
  rfl

theorem exhaust (M : Numbers) (a : Tree boxes M.toAxis) :
    a = plain M ∨ (∃ u v, a = arrow M u v) ∨ ∃ v, a = value M v := by
  obtain ⟨k,vals,args⟩ := a
  cases k with
  | unit =>
    left; refine Tree.ext ?_ ?_ ?_
    · rfl
    · intro i h; exact (Nat.not_lt_zero i h).elim
    · intro i h; exact (Nat.not_lt_zero i h).elim
  | arrow =>
    refine .inr (.inl ⟨args ⟨0,by decide⟩,args ⟨1,by decide⟩,?_⟩)
    refine Tree.ext ?_ ?_ ?_
    · rfl
    · intro i h; exact (Nat.not_lt_zero i h).elim
    · intro i h
      change i < 2 at h
      rcases (by omega : i = 0 ∨ i = 1) with rfl|rfl <;> rfl
  | box =>
    right
    refine .inr ⟨vals ⟨0,by decide⟩,?_⟩
    refine Tree.ext ?_ ?_ ?_
    · rfl
    · intro i h
      change i < 1 at h
      rw [show i = 0 by omega]; rfl
    · intro i h; exact (Nat.not_lt_zero i h).elim

theorem witness_iff (M : Numbers) (p : Query Unit) (ts : List (Tree boxes M.toAxis))
    (vs : List M.V) :
    (hidden p).holds M ts vs () ↔
      ∃ v, p.holds M (numbers M.toAxis (v :: vs)) () := by
  have shape (a : Tree boxes M.toAxis) :
      (Typed.eq noneInt t unit).holds M (a :: ts) vs () ↔ a = plain M := by
    have same : unit.eval M () (noneInt ()) (Typed.roots (a::ts)) vs = plain M := by
      refine Tree.ext ?_ ?_ ?_
      · rfl
      · intro i h; exact (Nat.not_lt_zero i h).elim
      · intro i h; exact (Nat.not_lt_zero i h).elim
    rw [Typed.holds,same]; rfl
  have logic (a : Tree boxes M.toAxis) :
      (Typed.allNum (Typed.imp (.eq noneInt t box) (.numeric p))).holds M (a :: ts) vs () ↔
        ∀ v, a = value M v → p.holds M (numbers M.toAxis (v :: vs)) () := by
    have same (v : M.V) : box.eval M () (noneInt ()) (Typed.roots (a::ts)) (v::vs) = value M v := by
      refine Tree.ext ?_ ?_ ?_
      · rfl
      · intro i h
        change i < 1 at h
        rw [show i = 0 by omega]; rfl
      · intro i h; exact (Nat.not_lt_zero i h).elim
    simp [Typed.allNum,Typed.imp,Typed.holds,same]
    rfl
  rw [hidden,Typed.holds]
  constructor
  · rintro ⟨a,⟨nonunit,nonarrow⟩,all⟩
    have cases := (exhaust M a).resolve_left (fun eq => nonunit ((shape a).mpr eq))
    obtain ⟨v,rfl⟩ := cases.resolve_left (fun ⟨_,_,eq⟩ => (arrow_iff M a ts vs).mp nonarrow _ _ eq)
    exact ⟨v,(logic _).mp all _ rfl⟩
  · rintro ⟨v,hv⟩
    refine ⟨value M v,⟨fun h => ?_,(arrow_iff M _ _ _).mpr ?_⟩,(logic _).mpr ?_⟩
    · have bad := congrArg Tree.tag ((shape _).mp h)
      contradiction
    · intro l r eq
      have bad := congrArg Tree.tag eq
      contradiction
    · intro w eq
      have same : v = w := congrArg (Tree.field 0) eq
      rwa [← same]

theorem root_iff (M : Numbers) (ts : List (Tree boxes M.toAxis)) (vs : List M.V) :
    (hidden (root 2)).holds M ts vs () ↔ ∃ v, M.prod v v = M.cast 2 := by
  rw [witness_iff]
  apply exists_congr
  intro v
  rw [root,Query.holds_eq,Term.whole_eval]; rfl

/-- Dropping the Type-sort test in the nonlinear guard would permit a
    false positive on a goal with only one existential, of sort Ty. -/
theorem type_witness (M : Numbers) (realRoot : ∃ v, M.prod v v = M.cast 2) :
    (hidden (root 2)).Valid M ∧
    ¬ (hidden (root 2)).Sat M.fractions ∧
    (hidden (root 2)).neg.facts = ⟨true,true⟩ ∧
    (hidden (root 2)).neg.facts.filter .unsat = .unknown := by
  refine ⟨fun _ _ _ _ => (root_iff M _ _).mpr realRoot,?_,by decide,by decide⟩
  rintro ⟨_,ts,vs,_,ok⟩
  obtain ⟨v,eq⟩ := (root_iff M.fractions ts vs).mp ok
  exact M.no_rational_root _ eq

def twice : Query Unit := .eq noneInt (.times (.whole 2) x) (.whole 1)

theorem linear_neighbour (M : Numbers) :
    (hidden twice).compile.isSome ∧ (hidden twice).Valid M.fractions := by
  refine ⟨by decide,(Typed.linear_valid M M.fractions (by decide)).mp ?_⟩
  intro σ ts vs _
  refine (witness_iff M twice ts vs).mpr ⟨M.divide 2 (M.cast 1),?_⟩
  rw [twice,Query.holds_eq,Term.whole_eval,Term.eval,Term.whole_eval,M.prod_cast]
  exact M.divisible (by decide) _

end InvarGenT.Rational.Hidden
