import JCA.LocalSlots.Compiler

namespace JCA.LocalSlots
open Programs

variable {S X : Type} {r : S → Nat} {k p d : Nat}

/-- Three outcomes distinguish an unsupported declaration from an
    in-scope query that has no witness in the current table. -/
inductive Result (Q : Type) where
  | outside
  | miss
  | found (q : Q)

structure Cache (k p d : Nat) where
  table : Ranked.Cache k p
  valid : ∀ xs ∈ table, Packet.Valid xs

namespace Cache

/-- Load an arbitrary collection of examples, discarding invalid ones. -/
def checked (d : Nat) (xs : Ranked.Cache k p) : Cache k p d where
  table := xs.filter (fun w => Packet.check w)
  valid w mem := (Packet.check_iff w).mp (List.mem_filter.mp mem).2

def train (k p d n : Nat) : Cache k p d where
  table := Ranked.train k p d n
  valid _ mem := (Learn.invariant _ _ mem).1.1

def Complete (c : Cache k p d) := Learn.Ready (Ranked.examples k p d) c.table

end Cache

variable (c : Cache k p d) (P : Program r X) (symbols : Roster S)

def Inside (k p d : Nat) :=
  symbols.items.length ≤ k ∧ (∀ s, r s ≤ p) ∧ Restricted.NoCross P ∧ Restricted.Bounded P d

variable [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def supported (k p d : Nat) :=
  decide (symbols.items.length ≤ k) && symbols.items.all (fun s => decide (r s ≤ p)) &&
    Restricted.noCross P && Restricted.bounded P d

theorem supported_iff : supported P symbols k p d = true ↔ Inside P symbols k p d := by
  simp [supported,Inside,Restricted.noCross_iff,Restricted.bounded_iff,List.all_eq_true,
    symbols.complete,and_assoc]

variable [DecidableEq S]

def key (h : supported P symbols k p d = true) : Ranked.Key r k p :=
  Ranked.number symbols ((supported_iff P symbols).mp h).1 ((supported_iff P symbols).mp h).2.1

/-- Check all bounds, search the validated table and decode the
    inferred tuple back into the program's expanded signature. -/
def query : Result (X → P.Term Nat) :=
  if h : supported P symbols k p d then
    match (key P symbols h).solve P c.table with
    | none => .miss
    | some q => .found q
  else .outside

theorem outside : query c P symbols = .outside ↔ ¬Inside P symbols k p d := by
  rw [query,← supported_iff]
  split
  · split <;> simp_all
  · simp_all

theorem found {q} (h : query c P symbols = .found q) :
    Inside P symbols k p d ∧ Restricted.Accept P q := by
  unfold query at h
  split at h
  · rename_i good
    have facts := (supported_iff P symbols).mp good
    split at h
    · contradiction
    · rename_i w e
      cases h
      exact ⟨facts,(key P symbols good).sound P c.valid facts.2.2.1 e⟩
  · contradiction

theorem certificate {q} (h : query c P symbols = .found q)
    (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P symbols Γ inv (P.tag q) P.result ∧
      P.Solution (Restricted.Plan.install P q P.result (Restricted.synthesize P q)) := by
  have ok := (found c P symbols h).2
  exact ⟨(Restricted.accepts_iff P symbols Γ inv _).mp ok,
    Restricted.Plan.accepted _ _ _ _ ok (Restricted.calls P q ok) (by simp)⟩

theorem miss (done : c.Complete) :
    query c P symbols = .miss ↔ Inside P symbols k p d ∧
      ¬HasPrefixAnswer P.univ P.premise P.conclusion := by
  rw [query,← supported_iff]
  split
  · rename_i h
    have facts := (supported_iff P symbols).mp h
    rw [← (key P symbols h).exact P symbols done facts.2.2.1 facts.2.2.2]
    split <;> simp_all
  · simp_all

end JCA.LocalSlots
