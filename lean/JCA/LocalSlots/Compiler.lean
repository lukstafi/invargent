import JCA.LocalSlots.Ranked
import JCA.LocalSlots.Queries

namespace JCA.LocalSlots.Ranked
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {k p d : Nat}

abbrev Cache (k p : Nat) := List (Packet (rank k p))

def examples (k p d : Nat) := catalog (rank k p) (syms k p) d

def train (k p d : Nat) := Learn.stage (syms k p) (examples k p d)

theorem enough (k p d : Nat) : ∃ t, Learn.Ready (examples k p d) (train k p d t) ∧
    ∀ u, t ≤ u → train k p d u = train k p d t :=
  Learn.converges _ _

namespace Key

variable (A : Key r k p) (P : Program r X)
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]
    {table : Cache k p}

instance betaEq (i : Bool) : DecidableEq ((A.rename P).β i) :=
  inferInstanceAs (DecidableEq (P.β i))
instance gammaEq (i : Bool) : DecidableEq ((A.rename P).γ i) :=
  inferInstanceAs (DecidableEq (P.γ i))

def run (table : Cache k p) := Machine.run table (A.rename P)

variable [DecidableEq X]

def solve (table : Cache k p) :=
  (fun q x => (A.down P).term (q x)) <$> LocalSlots.solve (A.rename P) table

theorem sound (valid : ∀ xs ∈ table, Packet.Valid xs)
    (sep : Restricted.NoCross P) {q} (e : A.solve P table = some q) :
    Restricted.Accept P q := by
  obtain ⟨w,h,rfl⟩ := Option.map_eq_some.mp e
  exact A.drop_accept P (Learn.sound _ valid (A.separate P sep) h)

/-- All intermediate stages already give sound source typings and
    witnesses in the program's own signature. -/
theorem early [DecidableEq S] (symbols : Roster S) (Γ : InvarGenT.Env)
    (inv : InvarGenT.Invariant) (sep : Restricted.NoCross P)
    {n q} (e : A.solve P (train k p d n) = some q) :
    Core.LiveType P symbols Γ inv (P.tag q) P.result ∧
      P.Solution (Restricted.Plan.install P q P.result (Restricted.synthesize P q)) := by
  have ok := A.sound P (fun _ m => (Learn.invariant _ _ m).1.1) sep e
  exact ⟨(Restricted.accepts_iff P symbols Γ inv _).mp ok,
    Restricted.Plan.accepted _ _ _ _ ok (Restricted.calls P q ok) (by simp)⟩

omit [DecidableEq X] in
theorem correct (symbols : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant)
    (ready : Learn.Ready (examples k p d) table)
    (sep : Restricted.NoCross P) (ht : Restricted.Bounded P d) :
    A.run P table = true ↔ Core.Inhabits P symbols Γ inv := by
  have allow := finite (rank k p) (syms k p) d (A.rename P) (A.bounded P ht)
  rw [run,Learn.exact_run _ ready (A.separate P sep) allow (syms k p),
    Restricted.Equivalence.raw (syms k p) Γ inv]
  exact (A.rename_iff P symbols Γ inv).symm

theorem exact (symbols : Roster S) (ready : Learn.Ready (examples k p d) table)
    (sep : Restricted.NoCross P) (ht : Restricted.Bounded P d) :
    (A.solve P table).isSome = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion := by
  rw [solve,Option.isSome_map,LocalSlots.solve,Option.isSome_map,← Machine.agrees,
    Restricted.Equivalence.raw symbols (fun _ _ => False) (fun _ => True)]
  exact A.correct P symbols _ _ ready sep ht

end Key
end JCA.LocalSlots.Ranked
