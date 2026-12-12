import JCA.Thesis.Matrix

/- Two single-sort calls to a positive JCAQP enumerator suffice. We work
   with the public row relation of a candidate. Projection has no effect
   on relevance or consistency. Validity with explicit private witness
   terms implies a winning strategy for the projected relation. -/
namespace JCA.Thesis

variable {I A : Type}

structure Schedule (I : Type) where
  input : I → Prop
  time : I → Nat

namespace Schedule

variable (q : Schedule I)

def Before (a b : I → A) (n : Nat) :=
  ∀ i, q.input i → q.time i < n → a i = b i

structure Legal (f : (I → A) → I → A) : Prop where
  copy : ∀ a i, q.input i → f a i = a i
  causal : ∀ a b i, ¬ q.input i → q.Before a b (q.time i) → f a i = f b i

def Wins (P : (I → A) → Prop) := ∃ f, q.Legal f ∧ ∀ a, P (f a)

theorem Wins.mono {q : Schedule I} {P R : (I → A) → Prop} (h : q.Wins P)
    (imp : ∀ r, P r → R r) : q.Wins R := by
  obtain ⟨f,l,ok⟩ := h
  exact ⟨f,l,fun a => imp _ (ok a)⟩

theorem Wins.project {q : Schedule I} {B : Type} {P : (I → A) → B → Prop}
    (w : (I → A) → B) (h : q.Wins (fun r => P r (w r))) :
    q.Wins (fun r => ∃ b, P r b) :=
  h.mono (fun _ hr => ⟨_,hr⟩)

def Answer (D C R : (I → A) → Prop) :=
  q.Wins R ∧ Live (fun r => D r ∧ R r) C

/-- For the forward implication even an arbitrary public relation works.
    The reverse uses the written conclusion itself, with no new names. -/
theorem closed (init : A) (C : (I → A) → Prop) :
    q.Wins C ↔ ∃ R, q.Answer (fun _ => True) C R := by
  constructor
  · rintro ⟨f,l,ok⟩
    exact ⟨C,⟨f,l,ok⟩,⟨_,trivial,ok (fun _ => init)⟩,fun _ h => h.2⟩
  · rintro ⟨_,win,_,rel⟩
    exact win.mono (fun _ h => rel _ ⟨trivial,h⟩)

def universal (I : Type) : Schedule I := ⟨fun _ => True,fun _ => 0⟩

/-- An all-universal answer covers every row. The guard still needs a
    witness, supplied by consistency. Conversely the empty answer works. -/
theorem strict (D C : (I → A) → Prop) :
    Live D C ↔ ∃ R, (universal I).Answer D C R := by
  constructor
  · rintro ⟨⟨r,hr⟩,rel⟩
    exact ⟨fun _ => True,⟨id,⟨fun _ _ _ => rfl,fun _ _ _ h => (h trivial).elim⟩,
      fun _ => trivial⟩,⟨r,hr,trivial⟩,fun _ h => rel _ h.1⟩
  · rintro ⟨_,⟨f,l,ok⟩,⟨r,hr,_⟩,rel⟩
    refine ⟨⟨r,hr⟩,?_⟩
    intro a ha
    have eq : f a = a := funext fun i => l.copy a i trivial
    exact rel a ⟨ha,eq ▸ ok a⟩

/-- Only the order of earlier inputs relative to each output matters.
    This permits consecutive existential moves at one time stamp. -/
theorem reorder {p : Schedule I} (same : ∀ i, q.input i ↔ p.input i)
    (order : ∀ i j, q.input i → ¬ q.input j →
      (q.time i < q.time j ↔ p.time i < p.time j)) (F : (I → A) → Prop) :
    q.Wins F ↔ p.Wins F := by
  constructor
  · rintro ⟨f,h,ok⟩
    refine ⟨f,⟨fun a i hi => h.copy a i ((same i).mpr hi),?_⟩,ok⟩
    intro a b i hi before
    have neg := mt (same i).mp hi
    exact h.causal a b i neg (fun j hj lt =>
      before j ((same j).mp hj) ((order j i hj neg).mp lt))
  · rintro ⟨f,h,ok⟩
    refine ⟨f,⟨fun a i hi => h.copy a i ((same i).mp hi),?_⟩,ok⟩
    intro a b i hi before
    exact h.causal a b i (mt (same i).mpr hi) (fun j hj lt =>
      before j ((same j).mpr hj) ((order j i ((same j).mpr hj) hi).mpr lt))

end Schedule

namespace Component

variable {S K X H : Type} {F : Signature S K} {E V Y : S → Type}
  (Q : Prefix X Y) (p : X → Term F E H) (M : Sem Y E V) (G : Tests Y V) (s : S)

abbrev Move := Y s ⊕ Frozen Q p s

def schedule : Schedule (Move Q p s) where
  input := Sum.elim (Q.side s).input (fun _ => False)
  time := Sum.elim (Q.side s).time (fun z => Q.types.time z.x)

def matrix (r : Move Q p s → V s) :=
  G s (fun y => r (.inl y)) ∧ ∀ z, r (.inr z) = M s (fun y => r (.inl y)) z.expr

theorem game (init : V s) :
    Nonempty (Component Q p M G s) ↔
      (schedule Q p s).Wins (matrix Q p M G s) := by
  constructor
  · rintro ⟨d⟩
    let orig (a : Move Q p s → V s) := fun y => a (.inl y)
    let f (a : Move Q p s → V s) := Sum.elim (d.play (orig a)) (d.freeze (orig a))
    refine ⟨f,⟨?_,?_⟩,fun a => ⟨d.holds _,d.final _⟩⟩
    · rintro a (y | z) h
      · exact d.input _ y h
      · exact h.elim
    · rintro a b (y | z) h before
      · exact d.causal _ _ y h (fun j => before (.inl j))
      · exact d.early _ _ z (fun j => before (.inl j))
  · rintro ⟨f,l,ok⟩
    let pad (a : Y s → V s) : Move Q p s → V s := Sum.elim a (fun _ => init)
    have extend {a b : Y s → V s} {n}
        (same : (Q.side s).Before a b n) :
        (schedule Q p s).Before (pad a) (pad b) n := by
      rintro (y | z) h lt
      · exact same y h lt
      · exact h.elim
    refine ⟨⟨fun a y => f (pad a) (.inl y),fun a z => f (pad a) (.inr z),
      fun a y hy => l.copy _ (.inl y) hy,?_,?_,
      fun a => (ok (pad a)).1,fun a => (ok (pad a)).2⟩⟩
    · exact fun a b y hy same => l.causal _ _ (.inl y) hy (extend same)
    · exact fun a b z same => l.causal _ _ (.inr z) (fun h => h) (extend same)

theorem positive (init : V s) :
    Nonempty (Component Q p M G s) ↔ ∃ R,
      (schedule Q p s).Answer (fun _ => True) (matrix Q p M G s) R :=
  (game Q p M G s init).trans (Schedule.closed _ init _)

end Component
end JCA.Thesis
