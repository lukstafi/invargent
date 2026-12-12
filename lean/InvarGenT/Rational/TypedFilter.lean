import InvarGenT.Rational.Typed
import InvarGenT.Rational.Filter

namespace InvarGenT.Rational
variable {S : Signature} {Γ : Type} {n : Nat}

def embedTree (M : Numbers) : Tree S M.Q → Tree S M.toAxis := Tree.map M.embed

theorem embedTree_injective (M : Numbers) {x y : Tree S M.Q} :
    embedTree M x = embedTree M y ↔ x = y :=
  ⟨Tree.map_inj (fun eq => M.embed_injective.mp eq),congrArg _⟩

theorem numbers_embed (M : Numbers) (vs : List M.Q.V) :
    numbers M.toAxis (vs.map M.embed) = M.embed ∘ numbers M.Q vs := by
  funext i
  simp only [numbers,Function.comp_apply,List.getElem?_map]
  cases vs[i]? <;> rfl

theorem TypeTerm.embed_eval (M : Numbers) (σ : Γ) (ι : Integers)
    (ts : List (Tree S M.Q)) (vs : List M.Q.V) (t : TypeTerm S Γ n)
    (enough : n ≤ ts.length) :
    t.eval M σ ι (Typed.roots (ts.map (embedTree M))) (vs.map M.embed) =
      embedTree M (t.eval M.fractions σ ι (Typed.roots ts) vs) := by
  induction t with
  | var i =>
    have bound := Nat.lt_of_lt_of_le i.isLt enough
    simp [eval,Typed.roots,bound]; rfl
  | node h v cs ih =>
    rw [eval,eval]
    unfold embedTree Head.form
    rw [Tree.map]
    congr 1
    · funext i
      rw [numbers_embed]
      exact Term.eval_embed M (numbers M.Q vs) ι _
    · funext i
      exact ih _

namespace Typed

def directed (forward : Bool) : {Γ : Type} → {n : Nat} → Typed S Γ n → Bool
  | _, _, .numeric p => p.directed forward
  | _, _, .eq .. => true
  | _, _, .neg p => directed (!forward) p
  | _, _, .both p q => directed forward p && directed forward q
  | _, _, .someNum p => forward && directed forward p
  | _, _, .someTree p => forward && directed forward p
  | _, _, .someShared p => directed forward p

/-- Each type witness may carry numerical indices, even if the formula
    binds no number witnesses directly. Both binders need the same sign. -/
theorem restrict (M : Numbers) {p : Typed S Γ n} {forward : Bool}
    (h : p.directed forward) (ts : List (Tree S M.Q)) (vs : List M.Q.V)
    (σ : Γ) (enough : n ≤ ts.length) :
    Query.Goes forward (p.holds M.fractions ts vs σ)
      (p.holds M (ts.map (embedTree M)) (vs.map M.embed) σ) := by
  induction p generalizing forward ts vs with
  | numeric p =>
    rw [holds,holds,numbers_embed]
    exact Query.restrict M h _ _
  | eq ι s t =>
    rw [holds,holds,TypeTerm.embed_eval M _ _ _ _ _ enough,TypeTerm.embed_eval M _ _ _ _ _ enough,
      embedTree_injective]
    cases forward <;> exact id
  | neg p ih =>
    specialize ih (forward := !forward) h ts vs σ enough
    cases forward <;> exact mt ih
  | both p q ih jh =>
    obtain ⟨hp,hq⟩ := Bool.and_eq_true _ _ |>.mp h
    cases forward <;> exact fun z => ⟨ih hp ts vs σ enough z.1,jh hq ts vs σ enough z.2⟩
  | someNum p ih =>
    obtain ⟨rfl,hp⟩ := Bool.and_eq_true _ _ |>.mp h
    exact fun ⟨v,hv⟩ => ⟨M.embed v,ih hp _ (v :: vs) σ enough hv⟩
  | someTree p ih =>
    obtain ⟨rfl,hp⟩ := Bool.and_eq_true _ _ |>.mp h
    exact fun ⟨t,ht⟩ => ⟨embedTree M t,ih hp (t :: ts) vs σ (Nat.succ_le_succ enough) ht⟩
  | someShared p ih =>
    cases forward <;> exact fun ⟨i,hi⟩ => ⟨i,ih h ts vs (σ,i) enough hi⟩

theorem directed_sat (M : Numbers) {p : Typed S Γ n} (allowed : p.directed true) :
    p.Sat M.fractions → p.Sat M := by
  rintro ⟨σ,ts,vs,enough,ok⟩
  exact ⟨σ,_,_,by rwa [List.length_map],restrict M allowed ts vs σ enough ok⟩

theorem directed_valid (M : Numbers) {p : Typed S Γ n} (allowed : p.directed false) :
    p.Valid M → p.Valid M.fractions := by
  intro valid σ ts vs enough
  exact restrict M allowed ts vs σ enough (valid σ _ _ (by rwa [List.length_map]))

def facts (p : Typed S Γ n) : Facts := ⟨!p.compile.isSome,!p.directed true⟩

theorem filter_correct (M : Numbers) {p : Typed S Γ n} {raw : Symbolic.Result}
    (solver : Accurate (p.Sat M) raw) :
    Accurate (p.Sat M.fractions) (p.facts.filter raw) := by
  by_cases lin : p.compile.isSome
  · simpa [facts,Facts.filter,lin,linear_sat M.fractions M lin] using solver
  · by_cases dir : p.directed true
    · cases raw with
      | unsat =>
        simpa [facts,Facts.filter,lin,dir,Accurate] using mt (directed_sat M dir) solver
      | _ => simp [facts,Facts.filter,lin,dir,Accurate]
    · simp [facts,Facts.filter,lin,dir,Accurate]

end Typed
end InvarGenT.Rational
