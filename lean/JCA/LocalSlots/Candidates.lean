import JCA.LocalSlots.Bridge

namespace JCA.LocalSlots.Learn
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {ps : List (Profile r)}
    {xs ys : Packet r} {table : List (Packet r)} {m n : Nat}

def Over (ps : List (Profile r)) (xs : Packet r) := ∀ x ∈ xs, x.1 ∈ ps

def Good (ps : List (Profile r)) (xs : Packet r) := Packet.Valid xs ∧ Over ps xs

def letters (syms : Roster S) : List (S ⊕ Bool) :=
  .inr false :: .inr true :: syms.items.map .inl

theorem all_letters (syms : Roster S) (s : S ⊕ Bool) : s ∈ letters syms := by
  rcases s with s|(_|_) <;> simp [letters,syms.complete]

def cost (x : Entry r) :=
  max (Decision.height x.2) ((x.2.vars.map Nat.succ).foldr max 0)

def budget (xs : Packet r) := max xs.length ((xs.map cost).foldr max 0)

def entries (syms : Roster S) (ps : List (Profile r)) (n : Nat) : List (Entry r) :=
  ps.flatMap fun p => (Decision.terms (wire r) (letters syms) (List.range n) n).map (Prod.mk p)

/-- Bound the number of slots, term height, and number of parameters,
    independently of the size of a future query. -/
def candidates (syms : Roster S) (ps : List (Profile r)) (n : Nat) : List (Packet r) :=
  (List.range (n+1)).flatMap fun k =>
    (Decision.tuples k (fun _ => entries syms ps n)).map List.ofFn

variable (syms : Roster S)

theorem entry_iff (x : Entry r) : x ∈ entries syms ps n ↔ x.1 ∈ ps ∧ cost x ≤ n := by
  have bo : (x.2.vars.map Nat.succ).foldr max 0 ≤ n ↔
      ∀ z, occurs z x.2 → z ∈ List.range n := by
    constructor
    · intro h z o
      exact List.mem_range.mpr (Nat.le_trans
        (le_max (List.mem_map.mpr ⟨_,(mem_vars ..).mpr o,rfl⟩)) h)
    · intro h
      apply max_le
      intro j m
      obtain ⟨z,e,rfl⟩ := List.mem_map.mp m
      exact List.mem_range.mp (h z ((mem_vars ..).mp e))
  rcases x with ⟨p,q⟩
  simp only [entries,List.mem_flatMap,List.mem_map,Prod.mk.injEq,
    Decision.mem_terms (all_letters syms),Decision.height_iff,cost,Nat.max_le,bo]
  simp

theorem candidates_iff : xs ∈ candidates syms ps n ↔ Over ps xs ∧ budget xs ≤ n := by
  rw [candidates,List.mem_flatMap]
  constructor
  · rintro ⟨k,lt,h⟩
    obtain ⟨w,mem,rfl⟩ := List.mem_map.mp h
    have each (x) (m : x ∈ List.ofFn w) : x.1 ∈ ps ∧ cost x ≤ n := by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
      exact (entry_iff syms _).mp ((Decision.mem_tuples ..).mp mem j)
    refine ⟨fun x m => (each x m).1,Nat.max_le.mpr ⟨?_,?_⟩⟩
    · rw [List.length_ofFn]
      exact Nat.le_of_lt_succ (List.mem_range.mp lt)
    · apply max_le
      intro _ m
      obtain ⟨_,hit,rfl⟩ := List.mem_map.mp m
      exact (each _ hit).2
  · rintro ⟨over,h⟩
    obtain ⟨len,sz⟩ := Nat.max_le.mp h
    refine ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le len),
      List.mem_map.mpr ⟨xs.get,(Decision.mem_tuples ..).mpr ?_,?_⟩⟩
    · intro j
      exact (entry_iff syms _).mpr ⟨over _ (xs.get_mem j),Nat.le_trans
        (le_max (List.mem_map.mpr ⟨_,xs.get_mem j,rfl⟩)) sz⟩
    · apply List.ext_getElem
      · simp
      · intro i h₁ h₂; simp

end JCA.LocalSlots.Learn
