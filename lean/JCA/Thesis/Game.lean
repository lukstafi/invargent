import JCA.Thesis.Syntax

/- A tape supplies all universal moves. An existential response must be
   constant on tapes agreeing on the earlier universal moves. The time
   stamps let us project a mixed prefix without renumbering it. -/
namespace JCA.Thesis

variable {S K X H : Type} {F : Signature S K}
    {E V Y : S → Type}

structure Clock (X : Type) where
  input : X → Prop
  time : X → Nat
  distinct : ∀ {x y}, time x = time y → x = y

def Clock.Before {A : Type} (q : Clock X) (a b : X → A) (n : Nat) :=
  ∀ x, q.input x → q.time x < n → a x = b x

structure Prefix (X : Type) (Y : S → Type) where
  types : Clock X
  side : (s : S) → Clock (Y s)

structure Row (F : Signature S K) (V : S → Type) (X : Type) (Y : S → Type) where
  types : X → Ty F V
  side : Family Y V

abbrev Sem (Y E V : S → Type) := (s : S) → (Y s → V s) → E s → V s
abbrev Tests (Y V : S → Type) := (s : S) → (Y s → V s) → Prop

def readSide (M : Sem Y E V) (r : Family Y V) : Family E V :=
  fun s => M s (r s)

variable (Q : Prefix X Y)

def Prefix.Before (a b : Row F V X Y) (n : Nat) :=
  Q.types.Before a.types b.types n ∧ ∀ s, (Q.side s).Before (a.side s) (b.side s) n

structure Prefix.Legal (f : Row F V X Y → Row F V X Y) : Prop where
  typeInput : ∀ a x, Q.types.input x → (f a).types x = a.types x
  sideInput : ∀ a s y, (Q.side s).input y → (f a).side s y = a.side s y
  typeCausal : ∀ a b x, ¬ Q.types.input x → Q.Before a b (Q.types.time x) →
    (f a).types x = (f b).types x
  sideCausal : ∀ a b s y, ¬ (Q.side s).input y → Q.Before a b ((Q.side s).time y) →
    (f a).side s y = (f b).side s y

def Prefix.Wins (P : Row F V X Y → Prop) :=
  ∃ f, Q.Legal f ∧ ∀ a, P (f a)

variable (p : X → Term F E H) (M : Sem Y E V) (G : Tests Y V)

/-- The solved form includes *every* type coordinate, even if a move
    occurs in no equation. Its holes are shared between coordinates. -/
def Realizes (r : Row F V X Y) :=
  (∀ s, G s (r.side s)) ∧ ∃ θ, ∀ x, r.types x = (p x).eval (readSide M r.side) θ

def Prefix.Fresh :=
  ∀ u, Q.types.input u → ∃ h, p u = .hole h ∧
    ∀ x, Q.types.time x < Q.types.time u → ¬ (p x).Occurs h

/-- A frozen move is indexed by its enclosing coordinate and address.
    Its time is that of the enclosing type, regardless of the variables
    that occur in its expression. -/
structure Frozen (s : S) where
  x : X
  output : ¬ Q.types.input x
  expr : E s
  path : Term.Leaf s expr (p x)

structure Component (s : S) where
  play : (Y s → V s) → Y s → V s
  freeze : (Y s → V s) → Frozen Q p s → V s
  input : ∀ a y, (Q.side s).input y → play a y = a y
  causal : ∀ a b y, ¬ (Q.side s).input y →
    (Q.side s).Before a b ((Q.side s).time y) → play a y = play b y
  early : ∀ a b z, (Q.side s).Before a b (Q.types.time z.x) → freeze a z = freeze b z
  holds : ∀ a, G s (play a)
  final : ∀ a z, freeze a z = M s (play a) z.expr

theorem Prefix.fresh_of_wins (many : Ty.Diverse F V) (init : Family Y V)
    (win : Q.Wins (Realizes p M G)) : Q.Fresh p := by
  obtain ⟨play,legal,ok⟩ := win
  intro u hu
  cases e : p u with
  | node k _ _ =>
    obtain ⟨z,other⟩ := many.other k
    let a : Row F V X Y := ⟨fun _ => z, init⟩
    obtain ⟨θ,real⟩ := (ok a).2
    have eq := real u
    rw [legal.typeInput a u hu,e] at eq
    exact (other (congrArg Ty.root eq)).elim
  | hole h =>
    classical
    refine ⟨h,rfl,?_⟩
    intro x lt occ
    obtain ⟨z,w,diff⟩ := many
    let a : Row F V X Y := ⟨fun _ => z, init⟩
    let b : Row F V X Y := ⟨fun j => if j = u then w else z, init⟩
    have same (j : X) (hj : Q.types.time j < Q.types.time u) : a.types j = b.types j := by
      have ne : j ≠ u := by rintro rfl; omega
      simp [a,b,ne]
    have early : (play a).types x = (play b).types x := by
      by_cases hx : Q.types.input x
      · rw [legal.typeInput a x hx, legal.typeInput b x hx, same x lt]
      · exact legal.typeCausal a b x hx
          ⟨fun j _ hj => same j (Nat.lt_trans hj lt),fun _ _ _ _ => rfl⟩
    obtain ⟨θ,r⟩ := (ok a).2
    obtain ⟨φ,t⟩ := (ok b).2
    have fixed := Term.recover_hole occ ((r x).symm.trans (early.trans (t x)))
    have clash : (play a).types u = (play b).types u := by
      rw [r u,t u,e,Term.eval,Term.eval,fixed]
    rw [legal.typeInput a u hu,legal.typeInput b u hu] at clash
    apply diff
    exact congrArg Ty.root (show z = w by simpa [a,b] using clash)

end JCA.Thesis

namespace JCA.Thesis
variable {S K X H : Type} {F : Signature S K} {E V Y : S → Type}
  {Q : Prefix X Y} {p : X → Term F E H} {M : Sem Y E V} {G : Tests Y V}

/-- Fix every other sort, including the type tape. -/
noncomputable def focus (r : Row F V X Y) (s : S) (a : Y s → V s) : Row F V X Y := by
  classical
  exact ⟨r.types, fun t => if h : s = t then h ▸ a else r.side t⟩

@[simp] theorem focus_same (r : Row F V X Y) (s : S) (a : Y s → V s) :
    (focus r s a).side s = a := by simp [focus]

theorem focus_before (r : Row F V X Y) {s : S} {a b : Y s → V s} {n : Nat}
    (same : (Q.side s).Before a b n) :
    Q.Before (focus r s a) (focus r s b) n := by
  refine ⟨fun _ _ _ => rfl,?_⟩
  intro t y hy lt
  by_cases eq : s = t
  · subst t; simpa using same y hy lt
  · simp [focus,eq]

/-- The value of each exposed expression is already determined when the
    type is played. Leaf recovery proves causality of the new moves. -/
theorem project (init : Row F V X Y) (win : Q.Wins (Realizes p M G)) (s : S) :
    Nonempty (Component Q p M G s) := by
  obtain ⟨f,legal,ok⟩ := win
  let run a := f (focus init s a)
  refine ⟨⟨fun a => (run a).side s,fun a z => M s ((run a).side s) z.expr,
    ?_,?_,?_,fun a => (ok (focus init s a)).1 s,fun _ _ => rfl⟩⟩
  · intro a y hy
    simpa [run] using legal.sideInput (focus init s a) s y hy
  · intro a b y hy same
    exact legal.sideCausal _ _ _ _ hy (focus_before init same)
  · intro a b z same
    obtain ⟨θ,r⟩ := (ok (focus init s a)).2
    obtain ⟨φ,t⟩ := (ok (focus init s b)).2
    have early := legal.typeCausal _ _ _ z.output (focus_before init same)
    exact Term.recover_leaf z.path ((r z.x).symm.trans (early.trans (t z.x)))

namespace Prefix

/-- A universal coordinate supplies its own hole. Ground all remaining
    holes independently of the tape. -/
noncomputable def assign (Q : Prefix X Y) (p : X → Term F E H) (base : Ty F V)
    (a : X → Ty F V) (h : H) : Ty F V := by
  classical
  exact if e : ∃ u, Q.types.input u ∧ p u = .hole h then a e.choose else base

theorem Fresh.unique (fresh : Q.Fresh p) {u v : X} {h : H}
    (hu : Q.types.input u) (hv : Q.types.input v)
    (eu : p u = .hole h) (ev : p v = .hole h) : u = v := by
  rcases Nat.lt_trichotomy (Q.types.time u) (Q.types.time v) with lt | eq | gt
  · obtain ⟨k,e,early⟩ := fresh v hv
    have same := Term.hole.inj (e.symm.trans ev)
    subst k
    exact (early u lt (by rw [eu]; exact rfl)).elim
  · exact Q.types.distinct eq
  · obtain ⟨k,e,early⟩ := fresh u hu
    have same := Term.hole.inj (e.symm.trans eu)
    subst k
    exact (early v gt (by rw [ev]; exact rfl)).elim

theorem Fresh.input (fresh : Q.Fresh p) (base : Ty F V) (a : X → Ty F V)
    (ρ : Family E V) {u : X} (hu : Q.types.input u) :
    (p u).eval ρ (Q.assign p base a) = a u := by
  classical
  obtain ⟨h,eq,_⟩ := fresh u hu
  have e : ∃ v, Q.types.input v ∧ p v = .hole h := ⟨u,hu,eq⟩
  have same := fresh.unique e.choose_spec.1 hu e.choose_spec.2 eq
  simp only [eq,Term.eval,assign,dif_pos e,same]

theorem Fresh.causal (fresh : Q.Fresh p) (base : Ty F V) {a b : X → Ty F V}
    {x : X} (hx : ¬ Q.types.input x) (same : Q.types.Before a b (Q.types.time x))
    {h : H} (occ : (p x).Occurs h) : Q.assign p base a h = Q.assign p base b h := by
  unfold assign
  split
  · rename_i e
    obtain ⟨hu,eu⟩ := e.choose_spec
    apply same _ hu
    rcases Nat.lt_trichotomy (Q.types.time e.choose) (Q.types.time x) with lt | eq | gt
    · exact lt
    · exact (hx (Q.types.distinct eq ▸ hu)).elim
    · obtain ⟨k,t,early⟩ := fresh _ hu
      have hk := Term.hole.inj (t.symm.trans eu)
      subst k
      exact (early x gt occ).elim
  · rfl

end Prefix

/-- Each side strategy sees only its own tape. A type response is written
    with the final side values. The frozen equalities let us replace every
    leaf by a value already available at this move. -/
theorem interleave (base : Ty F V) (fresh : Q.Fresh p)
    (games : ∀ s, Nonempty (Component Q p M G s)) : Q.Wins (Realizes p M G) := by
  let d s := Classical.choice (games s)
  let side (a : Row F V X Y) : Family Y V := fun s => (d s).play (a.side s)
  let play (a : Row F V X Y) : Row F V X Y :=
    ⟨fun x => (p x).eval (readSide M (side a)) (Q.assign p base a.types),side a⟩
  refine ⟨play,⟨?_,?_,?_,?_⟩,fun a =>
    ⟨fun s => (d s).holds _,Q.assign p base a.types,fun _ => rfl⟩⟩
  · intro a u hu; exact fresh.input base a.types _ hu
  · intro a s y hy; exact (d s).input _ _ hy
  · intro a b x hx before
    refine Term.eval_congr (fun _ occ => fresh.causal base hx before.1 occ) ?_
    intro s e path
    let z : Frozen Q p s := ⟨x,hx,e,path⟩
    exact ((d s).final (a.side s) z).symm.trans
      (((d s).early _ _ z (before.2 s)).trans ((d s).final (b.side s) z))
  · intro a b s y hy before; exact (d s).causal _ _ y hy (before.2 s)

/-- Theorem 4.5R, compatibility lemma for the solved type patterns.
    No finiteness or decidability condition on the side carriers is used. -/
theorem compatibility (many : Ty.Diverse F V) (init : Family Y V) :
    Q.Wins (Realizes p M G) ↔ Q.Fresh p ∧ ∀ s, Nonempty (Component Q p M G s) := by
  obtain ⟨base,b,h⟩ := many
  constructor
  · intro win
    exact ⟨Q.fresh_of_wins p M G ⟨base,b,h⟩ init win,project ⟨fun _ => base,init⟩ win⟩
  · rintro ⟨fresh,games⟩
    exact interleave base fresh games

end JCA.Thesis
