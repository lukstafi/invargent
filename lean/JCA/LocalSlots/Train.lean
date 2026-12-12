import JCA.LocalSlots.Candidates

namespace JCA.LocalSlots.Learn
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {ps : List (Profile r)}
    {xs ys : Packet r} {table : List (Packet r)} {m n : Nat}

attribute [local instance] Decision.termEq
variable [DecidableEq S]

def BelowPacket (xs ys : Packet r) := Below xs Prod.fst ys Prod.fst

theorem trans {zs : Packet r} (h : BelowPacket xs ys) (g : BelowPacket ys zs) :
    BelowPacket xs zs :=
  fun i => ⟨Nat.le_trans (h i).1 (g i).1, fun e => (g i).2 ((h i).2 e)⟩

def Covers (table : List (Packet r)) (xs : Packet r) :=
  ∃ ys ∈ table, BelowPacket ys xs

def Ready (ps : List (Profile r)) (table : List (Packet r)) :=
  (∀ xs ∈ table, Good ps xs) ∧ ∀ xs, Good ps xs → Covers table xs

def known (table : List (Packet r)) (xs : Packet r) :=
  table.any (fun ys => fits ys Prod.fst xs Prod.fst)

theorem known_iff : known table xs = true ↔ Covers table xs := by
  simp [known,List.any_eq_true,fits_iff,Covers,BelowPacket]

/-- Keep a positive example only when it reaches a new collection
    of slot multiplicities. Existing entries never change. -/
def offer (table : List (Packet r)) (xs : Packet r) :=
  if known table xs then table else if Packet.check xs then xs :: table else table

def train (table : List (Packet r)) (batch : List (Packet r)) := batch.foldl offer table

variable {batch : List (Packet r)}

theorem offer_in (mem : ys ∈ table) : ys ∈ offer table xs := by
  unfold offer
  split
  · exact mem
  split
  · exact .tail _ mem
  · exact mem

theorem train_in (mem : ys ∈ table) : ys ∈ train table batch := by
  induction batch generalizing table with
  | nil => exact mem
  | cons x xs ih => exact ih (offer_in mem)

theorem accepted (ok : Packet.Valid xs) : Covers (offer table xs) xs := by
  rw [offer]
  split
  · exact known_iff.mp ‹_›
  rw [if_pos ((Packet.check_iff xs).mpr ok)]
  exact ⟨xs,.head _,fun _ => ⟨Nat.le_refl _,id⟩⟩

theorem trained (mem : xs ∈ batch) (ok : Packet.Valid xs) : Covers (train table batch) xs := by
  induction batch generalizing table with
  | nil => cases mem
  | cons x l ih =>
    rcases List.mem_cons.mp mem with rfl|inTail
    · obtain ⟨ys,m,h⟩ := accepted (table := table) ok
      exact ⟨ys,train_in (batch := l) m,h⟩
    · exact ih inTail

theorem source (mem : ys ∈ train table batch) :
    ys ∈ table ∨ (ys ∈ batch ∧ Packet.Valid ys) := by
  induction batch generalizing table with
  | nil => exact .inl mem
  | cons x l ih =>
    rcases ih (table := offer table x) mem with m|⟨m,ok⟩
    · unfold offer at m
      split at m
      · exact .inl m
      split at m
      · rcases List.mem_cons.mp m with rfl|t
        · exact .inr ⟨.head _,(Packet.check_iff _).mp ‹_›⟩
        · exact .inl t
      · exact .inl m
    · exact .inr ⟨.tail _ m,ok⟩

theorem no_change (done : Ready ps table) (inClass : ∀ xs ∈ batch, Over ps xs) :
    train table batch = table := by
  induction batch with
  | nil => rfl
  | cons x l ih =>
    have same : offer table x = table := by
      by_cases ok : Packet.check x = true
      · exact if_pos (known_iff.mpr (done.2 x ⟨(Packet.check_iff _).mp ok,inClass x (.head _)⟩))
      · simp [offer,ok]
    rw [train,List.foldl_cons,same]
    exact ih (fun y m => inClass y (.tail _ m))

variable (syms : Roster S) (ps : List (Profile r))

def stage : Nat → List (Packet r)
  | 0 => []
  | k+1 => train (stage k) (candidates syms ps k)

theorem invariant (mem : xs ∈ stage syms ps n) : Good ps xs ∧ budget xs < n := by
  induction n with
  | zero => cases mem
  | succ n ih =>
    rcases source mem with prev|⟨batch,ok⟩
    · exact ⟨(ih prev).1,Nat.lt_succ_of_lt (ih prev).2⟩
    · obtain ⟨over,sz⟩ := (candidates_iff syms).mp batch
      exact ⟨⟨ok,over⟩,Nat.lt_succ_of_le sz⟩

theorem learned (h : Good ps xs) (bound : budget xs ≤ n) :
    Covers (stage syms ps (n+1)) xs :=
  trained ((candidates_iff syms).mpr ⟨h.2,bound⟩) h.1

end JCA.LocalSlots.Learn
