import JCA.LocalSlots.Basis

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}
variable [DecidableEq S] {d : Nat} {table : List (Packet r)}
    (P : Program r X) [db : ∀ i, DecidableEq (P.β i)] [dg : ∀ i, DecidableEq (P.γ i)]

open Restricted

/-- Look for a smaller positive example that uses exactly the same
    profiles. Check hidden field indices separately. -/
def pick (table : List (Packet r)) :=
  if clear P then table.find? (applicable P) else none

theorem picked {xs : Packet r} (h : pick P table = some xs) :
    Clear P ∧ xs ∈ table ∧ applicable P xs = true := by
  unfold pick at h
  split at h
  · exact ⟨(clear_iff P).mp ‹_›,List.mem_of_find?_eq_some h,List.find?_some h⟩
  · contradiction

theorem present :
    (pick P table).isSome = true ↔
      Clear P ∧ ∃ xs ∈ table, applicable P xs = true := by
  simp [pick,← clear_iff,apply_ite Option.isSome,List.find?_isSome]

theorem complete (B : Basis r d table) (sep : NoCross P) (ht : Bounded P d)
    {q : X → P.Term H} (ok : Accept P q) : (pick P table).isSome = true := by
  classical
  exact (present P).mpr ⟨clear_of_accept P ok,
    B.2 ⟨X,P,db,dg,sep,ht,numbered P.xs q,number_accept P ok⟩⟩

variable [DecidableEq X]

def solve (table : List (Packet r)) := assemble P <$> pick P table

theorem sound (B : Basis r d table) (sep : NoCross P)
    {q} (h : solve P table = some q) : Accept P q := by
  obtain ⟨xs,f,rfl⟩ := Option.map_eq_some.mp h
  obtain ⟨hidden,mem,fits⟩ := picked P f
  obtain ⟨s,rfl⟩ := B.1 xs mem
  letI := s.db
  letI := s.dg
  exact duplicate s.P P ((applicable_iff s.P P s.q).mp fits) s.apart s.yes sep hidden

theorem selected (B : Basis r d table) (sep : NoCross P)
    {q} (h : solve P table = some q)
    (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    Core.LiveType P syms Γ inv (P.tag q) P.result ∧
    P.Solution (Plan.install P q P.result (synthesize P q)) := by
  have ok := sound P B sep h
  exact ⟨(accepts_iff P syms Γ inv q).mp ok,
    Plan.accepted _ _ _ _ ok (calls P q ok) (by simp)⟩

omit [DecidableEq X] in
theorem inhabits (B : Basis r d table) (sep : NoCross P) (ht : Bounded P d)
    (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (pick P table).isSome = true ↔ Core.Inhabits P syms Γ inv := by
  classical
  rw [← exists_iff]
  constructor
  · intro h
    obtain ⟨xs,f⟩ := Option.isSome_iff_exists.mp h
    exact ⟨Nat,_,sound P B sep (Option.map_eq_some.mpr ⟨xs,f,rfl⟩)⟩
  · rintro ⟨_,_,ok⟩
    exact complete P B sep ht ok

theorem raw (B : Basis r d table) (sep : NoCross P) (ht : Bounded P d)
    (syms : Roster S) :
    (solve P table).isSome = true ↔ HasPrefixAnswer P.univ P.premise P.conclusion := by
  rw [solve,Option.isSome_map,Equivalence.raw syms (fun _ _ => False) (fun _ => True)]
  exact inhabits P B sep ht _ _ _

/-- Even an incomplete or untrusted cache yields checkable
    positive certificates. Try all fitting packets until one passes. -/
def replay (table : List (Packet r)) :=
  assemble P <$> table.find? (fun xs => applicable P xs && check P (assemble P xs))

theorem replay_sound {q} (h : replay P table = some q) : Accept P q := by
  obtain ⟨xs,f,rfl⟩ := Option.map_eq_some.mp h
  have both := List.find?_some f
  exact (Restricted.check_iff P _).mp (Bool.and_eq_true_iff.mp both).2

theorem replay_iff (B : Basis r d table) (sep : NoCross P) (ht : Bounded P d)
    (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    (replay P table).isSome = true ↔ Core.Inhabits P syms Γ inv := by
  constructor
  · intro h
    obtain ⟨_,f⟩ := Option.isSome_iff_exists.mp h
    exact (exists_iff P syms Γ inv).mp ⟨Nat,_,replay_sound P f⟩
  · intro h
    obtain ⟨xs,f⟩ := Option.isSome_iff_exists.mp ((inhabits P B sep ht syms Γ inv).mpr h)
    obtain ⟨_,m,fit⟩ := picked P f
    have ok := sound P B sep (Option.map_eq_some.mpr ⟨xs,f,rfl⟩)
    rw [replay,Option.isSome_map,List.find?_isSome]
    exact ⟨xs,m,Bool.and_eq_true_iff.mpr ⟨fit,(Restricted.check_iff P _).mpr ok⟩⟩

end JCA.LocalSlots
