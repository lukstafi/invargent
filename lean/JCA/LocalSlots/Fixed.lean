import JCA.LocalSlots.Query

namespace JCA.LocalSlots
open Programs

variable {S X : Type} {r : S → Nat} {k p d : Nat}

namespace Cache

/-- One executable procedure handles arbitrary programs, with all
    fragment tests included. An in-scope miss at an exact table rules
    out every live scheme over the expanded signature. -/
def Exact (c : Cache k p d) :=
  ∀ {S X : Type} {r : S → Nat} (P : Program r X) (symbols : Roster S)
    [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]
    [DecidableEq S] (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant),
    (query c P symbols = .outside ↔ ¬ Inside P symbols k p d) ∧
    (query c P symbols = .miss ↔ Inside P symbols k p d ∧
      ¬ HasPrefixAnswer P.univ P.premise P.conclusion) ∧
    ((∃ q, query c P symbols = .found q) ↔
      Inside P symbols k p d ∧ Core.Inhabits P symbols Γ inv) ∧
    ∀ q, query c P symbols = .found q →
      Core.LiveType P symbols Γ inv (P.tag q) P.result ∧
      P.Solution (Restricted.Plan.install P q P.result (Restricted.synthesize P q))

theorem exact {c : Cache k p d} (done : c.Complete) : c.Exact := by
  intro S X r P symbols dx db dg ds Γ inv
  refine ⟨outside c P symbols,miss c P symbols done,?_,
    fun _ h => certificate c P symbols h Γ inv⟩
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨inside,ok⟩ := found c P symbols h
    exact ⟨inside,(Restricted.exists_iff P symbols Γ inv).mp ⟨_,_,ok⟩⟩
  · rintro ⟨inside,ok⟩
    cases e : query c P symbols with
    | outside => exact ((outside c P symbols).mp e inside).elim
    | miss =>
      have no := ((miss c P symbols done).mp e).2
      exact (no ((Restricted.Equivalence.raw _ _ _ _).mpr ok)).elim
    | found => exact ⟨_,rfl⟩

end Cache

/-- Fix just the number of old symbols, their maximum arity and the
    maximum index height. One stage suffices for all these programs,
    including arbitrarily large arities of the datatype and fields.
    Every later stage uses the same table. -/
theorem fixed (k p d : Nat) :
    ∃ n, (Cache.train k p d n).Exact ∧ ∀ m, n ≤ m →
      (Cache.train k p d m).table = (Cache.train k p d n).table := by
  obtain ⟨n,done,eq⟩ := Ranked.enough k p d
  exact ⟨n,Cache.exact (c := Cache.train k p d n) done,eq⟩

end JCA.LocalSlots
