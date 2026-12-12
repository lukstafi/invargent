import InvarGenT.Rational.Constructor

namespace InvarGenT.Rational.TypeTerm

variable {S : Signature} {Γ : Type} {n : Nat}

def fieldTest (ι : Γ → Integers) (slot i : Nat) (s : Term) : Option (Mixed S Γ) :=
  Mixed.arithmetic (push (.field slot i) Place.num) <$>
    (Query.eq ι (.var (.num 0)) (s.rename Nat.succ id)).compile

/-- The field read occupies slot zero in the arithmetic test. Shift
    only the numeric variables of the right-hand term. -/
theorem field_iff (M : Numbers) (σ : Γ) (ι : Γ → Integers)
    (ts : List (Tree S M.toAxis)) (vs : List M.V) (slot : Nat) (x : Tree S M.toAxis)
    (hit : ts[slot]? = some x) (i : Nat) (s : Term)
    (p : Mixed S Γ) (eq : fieldTest ι slot i s = some p) :
    p.holds M.toAxis ts vs σ ↔ x.field i = s.eval M (numbers M.toAxis vs) (ι σ) := by
  obtain ⟨f,hf,rfl⟩ := Option.map_eq_some.mp eq
  rw [Mixed.holds,Query.compile_iff M hf,Query.holds_eq,Term.rename_eval]
  have head : (Place.read ts vs ∘ push (.field slot i) Place.num) 0 = x.field i := by
    simp [Function.comp,push,Place.read,hit]
  rw [← head]; rfl

/-- The first slot is the candidate type. Each child gets a fresh type
    slot. The offset locates the original variables below these slots. -/
def graph (ι : Γ → Integers) (slot offset : Nat) : TypeTerm S Γ n → Option (Mixed S Γ)
  | .var i => some (.same slot (offset+i.val))
  | .node h v us => do
    let f ← Mixed.every fun i => fieldTest ι slot i (v i)
    let g ← Mixed.every fun i =>
      (fun p => Mixed.someTree (.both (.child (slot+1) i 0) p)) <$>
        graph ι 0 (offset+1) (us i)
    pure (.both (.tags (fun σ tags => tags[slot]? = some (h.tag σ))) (.both f g))

def Located (ts : List (Tree S A)) (offset : Nat) (roots : Fin n → Tree S A) :=
  ∀ i, ts[offset+i.val]? = some (roots i)

theorem Located.step {ts : List (Tree S A)} {offset : Nat} {roots : Fin n → Tree S A}
    (h : Located ts offset roots) (x : Tree S A) : Located (x :: ts) (offset+1) roots := by
  intro i
  rw [show offset+1+i.val = offset+i.val+1 by omega,List.getElem?_cons_succ]
  exact h i

theorem graph_iff (M : Numbers) (σ : Γ) (ι : Γ → Integers)
    (roots : Fin n → Tree S M.toAxis) (vs : List M.V)
    (t : TypeTerm S Γ n) {slot offset : Nat} {p : Mixed S Γ}
    (eq : t.graph ι slot offset = some p)
    (ts : List (Tree S M.toAxis)) (x : Tree S M.toAxis)
    (hit : ts[slot]? = some x) (loc : Located ts offset roots) :
    p.holds M.toAxis ts vs σ ↔ x = t.eval M σ (ι σ) roots vs := by
  induction t generalizing slot offset p ts x with
  | var i =>
    cases eq
    simp [Mixed.holds,Rel,hit,loc i,eval]
  | node h v us ih =>
    let fields := fun i => fieldTest (S := S) ι slot i.val (v i)
    let kids := fun i : Fin h.arity =>
      (fun p => Mixed.someTree (.both (.child (slot+1) i 0) p)) <$>
        graph ι 0 (offset+1) (us i)
    change (do
      let f ← Mixed.every fields
      let g ← Mixed.every kids
      pure (.both (.tags (fun σ tags => tags[slot]? = some (h.tag σ))) (.both f g))) = some p at eq
    cases hf : Mixed.every fields <;> cases hg : Mixed.every kids <;> simp [hf,hg] at eq
    subst p
    rw [Mixed.holds,Mixed.holds,Mixed.holds,List.getElem?_map,hit,Option.map,
      Option.some.injEq,eval,Head.form_iff]
    apply and_congr_right
    intro tags
    apply and_congr
    · exact Mixed.every_iff hf _ _ _ _ _ (fun i => field_iff M σ ι ts vs slot x hit _ (v i))
    · apply Mixed.every_iff hg
      intro i q here
      obtain ⟨body,hb,rfl⟩ := Option.map_eq_some.mp here
      have bound : i.val < S.args x.tag := by rw [tags,h.args]; exact i.isLt
      rw [Mixed.holds]
      have one (u : Tree S M.toAxis) :
          (Mixed.both (.child (slot+1) i 0) body).holds M.toAxis (u :: ts) vs σ ↔
            x.child i = u ∧ u = (us i).eval M σ (ι σ) roots vs := by
        rw [Mixed.holds,ih i hb _ u rfl (loc.step u)]
        simp [Mixed.holds,Rel,hit,bound]
      simp only [one]
      simp

end InvarGenT.Rational.TypeTerm
