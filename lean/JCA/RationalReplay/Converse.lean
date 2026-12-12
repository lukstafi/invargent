import JCA.RationalReplay.Guarded

namespace JCA.RationalReplay
variable {S Q X : Type} {rank : S → Nat} {qs : List Q} {xs : List X}
  {p l r : Q → Pin rank X} {C D : Constraint rank (Q ⊕ X)}

/-- The answer can write the values of all coordinates directly in terms
    of slots. No private variables are necessary. -/
def explicit (xs : List X) (P : X → Pattern rank Q) :
    Constraint rank ((Q ⊕ X) ⊕ Empty) :=
  xs.map fun x => ⟨.hole (.inl (.inr x)),
    (P x).sub (Pattern.hole ∘ Sum.inl ∘ Sum.inl)⟩

theorem explicit_iff (allX : ∀ x, x ∈ xs) (P : X → Pattern rank Q)
    (t : Q ⊕ X → Rational.Tree rank) :
    Rational.projects (explicit xs P) t ↔
      t ∘ Sum.inr = fun x => Rational.eval (t ∘ Sum.inl) (P x) := by
  simp [Rational.projects,explicit,Rational.Holds,Rational.eval_sub,Rational.eval,
    allX,funext_iff,Function.comp_def]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨Empty.elim,h⟩⟩

theorem fixed (p : Q → Pin rank X) (P : X → Pattern rank Q)
    {u : Q → Rational.Tree rank} {v : X → Rational.Tree rank}
    (hp : u = ports p v) (hv : v = fun x => Rational.eval u (P x)) :
    ∀ q, u q = ((p q).sub P).val u := by
  intro q
  rw [Pin.val_sub,← hv]
  exact congrFun hp q

theorem explicit_row (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs)
    (P : X → Pattern rank Q) {v : X → Rational.Tree rank}
    (row : Row p C v) (obs : ∀ x, v x = Rational.eval (ports p v) (P x)) :
    Satisfies (premise qs p) C (Rational.projects (explicit xs P)) := by
  refine ⟨⟨Sum.elim (ports p v) v,(explicit_iff allX P _).mpr (funext obs),
    (holds_premise allQ p _ _).mpr rfl⟩,?_⟩
  intro t proj prem
  have hv := (explicit_iff allX P t).mp proj
  have ht := fixed p P (pinned allQ prem) hv
  have hu := fixed p P (u := ports p v) (v := v) rfl (funext obs)
  have eq := guarded_unique (fun q => (p q).sub P) ht hu
  rw [eq,← funext obs] at hv
  rw [decompose t,eq,hv]
  exact row

/-- A finite derivation for each pair of observations yields a common
    equational answer. Guarded uniqueness rules out unintended models
    even when the pins read the very coordinates the answer defines. -/
theorem converse (qs : List Q) (xs : List X)
    (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs) {v w : X → Rational.Tree rank}
    (left : Row l C v) (right : Row r D w)
    (gen : ∀ x, GeneratedF (ports l v) (ports r w) (v x) (w x)) :
    Answer qs l r C D := by
  obtain ⟨P,h⟩ := Classical.skolem.mp fun x => (gen x).pattern
  exact ⟨Empty,explicit xs P,explicit_row allQ allX P left (fun x => (h x).1),
    explicit_row allQ allX P right (fun x => (h x).2)⟩

end JCA.RationalReplay
