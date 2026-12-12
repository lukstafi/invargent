import InvarGenT.Rational.Graph

namespace InvarGenT.Rational

/-- A type equality can contain variables at any depth and a constructor
    can carry both numeric and type arguments. Every free type variable
    has an index in the current stack of size n. -/
inductive Typed (S : Signature) : Type → Nat → Type 1 where
  | numeric {Γ : Type} {n : Nat} (p : Query Γ) : Typed S Γ n
  | eq {Γ : Type} {n : Nat} (ι : Γ → Integers) (s t : TypeTerm S Γ n) : Typed S Γ n
  | neg {Γ : Type} {n : Nat} (p : Typed S Γ n) : Typed S Γ n
  | both {Γ : Type} {n : Nat} (p q : Typed S Γ n) : Typed S Γ n
  | someTree {Γ : Type} {n : Nat} (p : Typed S Γ (n+1)) : Typed S Γ n
  | someNum {Γ : Type} {n : Nat} (p : Typed S Γ n) : Typed S Γ n
  | someShared {Γ I : Type} {n : Nat} (p : Typed S (Γ × I) n) : Typed S Γ n

namespace Typed
variable {S : Signature} {A : Axis} {Γ I : Type} {n : Nat}

def roots (ts : List (Tree S A)) (i : Fin n) := ts[i.val]?.getD (.base _ _)

def holds (M : Numbers) (ts : List (Tree S M.toAxis)) (vs : List M.V) :
    {Γ : Type} → {n : Nat} → Typed S Γ n → Γ → Prop
  | _, _, .numeric p, σ => p.holds M (numbers M.toAxis vs) σ
  | _, _, .eq ι s t, σ =>
    s.eval M σ (ι σ) (roots ts) vs = t.eval M σ (ι σ) (roots ts) vs
  | _, _, .neg p, σ => ¬ p.holds M ts vs σ
  | _, _, .both p q, σ => p.holds M ts vs σ ∧ q.holds M ts vs σ
  | _, _, .someTree p, σ => ∃ x, p.holds M (x :: ts) vs σ
  | _, _, .someNum p, σ => ∃ v, p.holds M ts (v :: vs) σ
  | _, _, .someShared p, σ => ∃ i, p.holds M ts vs (σ,i)

def imp (p q : Typed S Γ n) : Typed S Γ n := .neg (.both p (.neg q))
def allNum (p : Typed S Γ n) : Typed S Γ n := .neg (.someNum (.neg p))
def allTree (p : Typed S Γ (n+1)) : Typed S Γ n := .neg (.someTree (.neg p))
def allShared (p : Typed S (Γ × I) n) : Typed S Γ n := .neg (.someShared (.neg p))

/-- Linear formulas can use existential type slots freely. We compare
    two type terms by matching both against one common slot. -/
def compile : {Γ : Type} → {n : Nat} → Typed S Γ n → Option (Mixed S Γ)
  | _, _, .numeric p => Mixed.arithmetic Place.num <$> p.compile
  | _, _, .eq ι s t => do
    let p ← s.graph ι 0 1
    let q ← t.graph ι 0 1
    pure (.someTree (.both p q))
  | _, _, .neg p => Mixed.neg <$> p.compile
  | _, _, .both p q => Mixed.both <$> p.compile <*> q.compile
  | _, _, .someTree p => Mixed.someTree <$> p.compile
  | _, _, .someNum p => Mixed.someNum <$> p.compile
  | _, _, .someShared p => Mixed.someShared <$> p.compile

theorem located {ts : List (Tree S A)} (enough : n ≤ ts.length)
    (x : Tree S A) : TypeTerm.Located (x :: ts) 1 (roots (n := n) ts) := by
  intro i
  have lt := Nat.lt_of_lt_of_le i.isLt enough
  rw [Nat.add_comm 1,List.getElem?_cons_succ]
  simp [roots,lt]

theorem compile_iff (M : Numbers) {p : Typed S Γ n} {q : Mixed S Γ}
    (h : p.compile = some q) (ts : List (Tree S M.toAxis)) (vs : List M.V)
    (σ : Γ) (enough : n ≤ ts.length) :
    q.holds M.toAxis ts vs σ ↔ p.holds M ts vs σ := by
  induction p generalizing ts vs with
  | numeric p =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact Query.compile_iff M hf _ _
  | eq ι s t =>
    cases hs : s.graph ι 0 1 <;> cases ht : t.graph ι 0 1 <;>
      simp [compile,hs,ht] at h
    subst q
    rw [Mixed.holds,holds]
    have step (x : Tree S M.toAxis) (u : TypeTerm S _ _) (f : Mixed S _)
        (ok : u.graph ι 0 1 = some f) :=
      TypeTerm.graph_iff M σ ι (roots ts) vs u ok (x :: ts) x rfl (located enough x)
    constructor
    · rintro ⟨x,hx,hy⟩
      exact ((step _ _ _ hs).mp hx).symm.trans ((step _ _ _ ht).mp hy)
    · intro equal
      exact ⟨_,(step _ _ _ hs).mpr rfl,(step _ _ _ ht).mpr equal⟩
  | neg p ih =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact not_congr (ih hf ts vs σ enough)
  | both p r ih jh =>
    cases hp : p.compile <;> cases hq : r.compile <;> simp [compile,hp,hq,Seq.seq] at h
    subst q
    exact and_congr (ih hp ts vs σ enough) (jh hq ts vs σ enough)
  | someNum p ih =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact exists_congr (fun v => ih hf ts (v :: vs) σ enough)
  | someTree p ih =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact exists_congr (fun t => ih hf (t :: ts) vs σ (Nat.succ_le_succ enough))
  | someShared p ih =>
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp h
    exact exists_congr (fun i => ih hf ts vs (σ,i) enough)

end Typed
end InvarGenT.Rational

namespace InvarGenT.Rational.Typed
variable {S : Signature} {Γ : Type} {n : Nat} {p : Typed S Γ n}

def Sat (M : Numbers) (p : Typed S Γ n) :=
  ∃ σ ts vs, n ≤ ts.length ∧ p.holds M ts vs σ

def Valid (M : Numbers) (p : Typed S Γ n) :=
  ∀ σ ts vs, n ≤ ts.length → p.holds M ts vs σ

theorem linear_iff (M : Numbers) (linear : p.compile.isSome)
    (σ : Γ) (ts : List (Tree S M.Q)) (vs : List M.Q.V) (enough : n ≤ ts.length) :
    p.holds M.fractions ts vs σ ↔
      p.holds M (ts.map (Tree.map M.embed)) (vs.map M.embed) σ := by
  obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp linear
  exact (compile_iff M.fractions eq ts vs σ enough).symm.trans
    ((q.rational_iff M.toAxis σ ts vs).trans
      (compile_iff M eq _ _ σ (by rwa [List.length_map])))

theorem lift (A B : Numbers) (linear : p.compile.isSome)
    (σ : Γ) (ts : List (Tree S A.toAxis)) (vs : List A.V) (enough : n ≤ ts.length) :
    ∃ us ws, n ≤ us.length ∧ (p.holds A ts vs σ ↔ p.holds B us ws σ) := by
  obtain ⟨q,eq⟩ := Option.isSome_iff_exists.mp linear
  obtain ⟨T,ps,ok,rfl,rfl⟩ := Play.realize A.toAxis B.toAxis q.depth q.budget ts vs
  have more : n ≤ (T.map Prod.snd).length := by simpa using enough
  exact ⟨_,_,more,(compile_iff A eq _ _ σ enough).symm.trans
    ((q.transfer σ ok).trans (compile_iff B eq _ _ σ more))⟩

theorem linear_sat (A B : Numbers) (linear : p.compile.isSome) : p.Sat A ↔ p.Sat B := by
  constructor
  · rintro ⟨σ,ts,vs,n,h⟩
    obtain ⟨us,ws,m,e⟩ := lift A B linear σ ts vs n
    exact ⟨σ,us,ws,m,e.mp h⟩
  · rintro ⟨σ,us,ws,n,h⟩
    obtain ⟨ts,vs,m,e⟩ := lift B A linear σ us ws n
    exact ⟨σ,ts,vs,m,e.mp h⟩

theorem linear_valid (A B : Numbers) (linear : p.compile.isSome) : p.Valid A ↔ p.Valid B := by
  constructor
  · intro all σ us ws n
    obtain ⟨ts,vs,m,e⟩ := lift B A linear σ us ws n
    exact e.mpr (all _ _ _ m)
  · intro all σ ts vs n
    obtain ⟨us,ws,m,e⟩ := lift A B linear σ ts vs n
    exact e.mpr (all _ _ _ m)

end InvarGenT.Rational.Typed
