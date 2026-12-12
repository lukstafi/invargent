import InvarGenT.Rational.Cover
import InvarGenT.Rational.TypedFilter

namespace InvarGenT.Rational
namespace Typed
variable {S : Signature} {M : Numbers} {Γ I : Type} {n : Nat}
  {pos : Bool} {p q : Typed S Γ n}

/-- Nonlinear strict comparisons may share variables with linear
    constructor equations. Type equations themselves stay linear. -/
def robust (pos : Bool) : {Γ : Type} → {n : Nat} → Typed S Γ n → Bool
  | _, _, .numeric p => p.robust pos
  | _, _, .eq ι s t => (Typed.eq ι s t).compile.isSome
  | _, _, .neg p => robust (!pos) p
  | _, _, .both p q => robust pos p && robust pos q
  | _, _, .someTree p => if pos then robust true p else p.someTree.compile.isSome
  | _, _, .someNum p => if pos then robust true p else p.someNum.compile.isSome
  | _, _, .someShared p => if pos then robust true p else p.someShared.compile.isSome

structure Covered (M : Numbers) (pos : Bool) (p : Typed S Γ n) : Prop where
  embed : ∀ σ ts vs, n ≤ ts.length → Signed pos (p.holds M.fractions ts vs σ) →
    Signed pos (p.holds M (ts.map (embedTree M)) (vs.map M.embed) σ)
  witness : ∀ σ ts vs, n ≤ ts.length → Signed pos (p.holds M ts vs σ) →
    ∃ f : Mixed S Γ, f.holds M.toAxis ts vs σ ∧
      ∀ σ' us ws, n ≤ us.length →
        f.holds M.Q us ws σ' → Signed pos (p.holds M.fractions us ws σ')

namespace Covered

theorem linear (M : Numbers) (pos : Bool) (ok : p.compile.isSome) : Covered M pos p := by
  constructor
  · exact fun σ ts vs n => (signed_iff pos (linear_iff M ok σ ts vs n)).mp
  · intro σ ts vs n h
    obtain ⟨f,hf⟩ := Option.isSome_iff_exists.mp ok
    cases pos with
    | true =>
      exact ⟨f,(compile_iff M hf _ _ _ n).mpr h,fun _ _ _ enough =>
        (compile_iff M.fractions hf _ _ _ enough).mp⟩
    | false =>
      exact ⟨.neg f,(not_congr (compile_iff M hf _ _ _ n)).mpr h,fun _ _ _ enough =>
        (not_congr (compile_iff M.fractions hf _ _ _ enough)).mp⟩

theorem numeric {a : Query Γ} (old : Cover M pos a) :
    Covered M pos (Typed.numeric (S := S) (n := n) a) := by
  constructor
  · intro σ ts vs _ h
    rw [holds,numbers_embed]
    exact old.embed σ _ h
  · intro σ ts vs _ h
    obtain ⟨f,real,guard⟩ := old.witness σ _ h
    exact ⟨.arithmetic Place.num f,real,fun _ _ _ _ => guard _ _⟩

theorem neg (old : Covered M (!pos) p) : Covered M pos (.neg p) := by
  constructor
  · exact fun σ ts vs n h =>
      (signed_neg ..).mpr (old.embed σ ts vs n ((signed_neg ..).mp h))
  · intro σ ts vs n h
    obtain ⟨f,real,guard⟩ := old.witness σ ts vs n ((signed_neg ..).mp h)
    exact ⟨f,real,fun u t v m h => (signed_neg ..).mpr (guard u t v m h)⟩

theorem both (left : Covered M pos p) (right : Covered M pos q) :
    Covered M pos (.both p q) := by
  cases pos with
  | true =>
    constructor
    · exact fun σ t v n h => ⟨left.embed σ t v n h.1,right.embed σ t v n h.2⟩
    · intro σ t v n h
      obtain ⟨f,real,guard⟩ := left.witness σ t v n h.1
      obtain ⟨g,true_,force⟩ := right.witness σ t v n h.2
      exact ⟨.both f g,⟨real,true_⟩,fun u ts vs m pass =>
        ⟨guard u ts vs m pass.1,force u ts vs m pass.2⟩⟩
  | false =>
    constructor
    · intro σ ts vs n h pass
      by_cases l : p.holds M.fractions ts vs σ
      · exact right.embed σ ts vs n (fun r => h ⟨l,r⟩) pass.2
      · exact left.embed σ ts vs n l pass.1
    · intro σ ts vs n h
      by_cases l : p.holds M ts vs σ
      · obtain ⟨f,real,guard⟩ := right.witness σ ts vs n (fun r => h ⟨l,r⟩)
        exact ⟨f,real,fun u t v m ok pass => guard u t v m ok pass.2⟩
      · obtain ⟨f,real,guard⟩ := left.witness σ ts vs n l
        exact ⟨f,real,fun u t v m ok pass => guard u t v m ok pass.1⟩

theorem someNum (inner : Covered M true p) : Covered M true (.someNum p) := by
  constructor
  · exact fun σ ts vs n ⟨x,h⟩ => ⟨M.embed x,inner.embed σ ts (x :: vs) n h⟩
  · rintro σ ts vs n ⟨x,h⟩
    obtain ⟨f,real,guard⟩ := inner.witness σ ts (x :: vs) n h
    exact ⟨.someNum f,⟨x,real⟩,fun u t v m ⟨y,ok⟩ => ⟨y,guard u t (y :: v) m ok⟩⟩

theorem someShared {p : Typed S (Γ × I) n} (inner : Covered M true p) :
    Covered M true (.someShared p) := by
  constructor
  · exact fun σ ts vs n ⟨i,h⟩ => ⟨i,inner.embed (σ,i) ts vs n h⟩
  · rintro σ ts vs n ⟨i,h⟩
    obtain ⟨f,real,guard⟩ := inner.witness (σ,i) ts vs n h
    exact ⟨.someShared f,⟨i,real⟩,fun u t v m ⟨j,ok⟩ => ⟨j,guard (u,j) t v m ok⟩⟩

theorem someTree {p : Typed S Γ (n+1)} (inner : Covered M true p) :
    Covered M true (.someTree p) := by
  constructor
  · exact fun σ ts vs n ⟨x,h⟩ => ⟨embedTree M x,inner.embed σ (x :: ts) vs (Nat.succ_le_succ n) h⟩
  · rintro σ ts vs n ⟨x,h⟩
    obtain ⟨f,real,guard⟩ := inner.witness σ (x :: ts) vs (Nat.succ_le_succ n) h
    exact ⟨.someTree f,⟨x,real⟩,fun u t v m ⟨y,ok⟩ =>
      ⟨y,guard u (y :: t) v (Nat.succ_le_succ m) ok⟩⟩

end Covered
end Typed
end InvarGenT.Rational

namespace InvarGenT.Rational.Typed
variable {M : Numbers} {Γ : Type} {S : Signature} {n : Nat} {p : Typed S Γ n}

theorem coverage (order : M.Positive) (arch : M.Archimedean) {pos : Bool} (ok : p.robust pos) :
    Covered M pos p := by
  induction p generalizing pos with
  | numeric a => exact Covered.numeric (Query.coverage order arch ok)
  | eq => exact Covered.linear M pos ok
  | neg p ih => exact Covered.neg (ih ok)
  | both p q ih jh =>
    obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact Covered.both (ih l) (jh r)
  | someNum p ih =>
    cases pos with
    | true => exact Covered.someNum (ih ok)
    | false => exact Covered.linear M false ok
  | someShared p ih =>
    cases pos with
    | true => exact Covered.someShared (ih ok)
    | false => exact Covered.linear M false ok
  | someTree p ih =>
    cases pos with
    | true => exact Covered.someTree (ih ok)
    | false => exact Covered.linear M false ok

theorem robust_sat (order : M.Positive) (arch : M.Archimedean) (ok : p.robust true) :
    p.Sat M.fractions ↔ p.Sat M := by
  have pass := coverage order arch ok
  constructor
  · rintro ⟨σ,ts,vs,m,h⟩
    exact ⟨σ,_,_,by rwa [List.length_map],pass.embed σ ts vs m h⟩
  · rintro ⟨σ,ts,vs,enough,h⟩
    obtain ⟨f,real,guard⟩ := pass.witness σ ts vs enough h
    obtain ⟨T,ps,matched,rfl,rfl⟩ := Play.realize M.toAxis M.Q f.depth f.budget ts vs
    have more : n ≤ (T.map Prod.snd).length := by simpa using enough
    exact ⟨σ,_,_,more,guard σ _ _ more ((f.transfer σ matched).mp real)⟩

def improve (p : Typed S Γ n) (raw : Symbolic.Result) :=
  if p.robust true then raw else p.facts.filter raw

theorem improve_correct (order : M.Positive) (arch : M.Archimedean) {raw : Symbolic.Result}
    (solver : Accurate (p.Sat M) raw) :
    Accurate (p.Sat M.fractions) (p.improve raw) := by
  unfold improve
  split
  · rename_i yes
    rwa [robust_sat order arch yes]
  · exact filter_correct M solver

theorem preserves (p : Typed S Γ n) (raw : Symbolic.Result) (ok : p.facts.filter raw ≠ .unknown) :
    p.improve raw = p.facts.filter raw := by
  unfold improve
  split
  · cases raw <;> simp [Facts.filter] at ok ⊢ <;> split <;> simp_all
  · rfl

end InvarGenT.Rational.Typed
