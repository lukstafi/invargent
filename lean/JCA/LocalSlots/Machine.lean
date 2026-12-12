import JCA.LocalSlots.Threshold

namespace JCA.LocalSlots.Machine
open Programs Pattern

variable {S X : Type} {r : S → Nat} (table : List (Packet r))

attribute [local instance] Decision.termEq
variable [DecidableEq S]

/-- Read one profile at a time. A flag remembers whether a letter
    outside the table has occurred. Counts saturate at a fixed limit. -/
def book := Fixed.dedup (table.flatten.map Prod.fst)

abbrev Idx := Fin (book table).length
abbrev Counter := Fin (limit table + 1)
abbrev State := Bool × (Idx table → Counter table)

def states : List (State table) :=
  [false,true].flatMap fun b =>
    (Decision.tuples (book table).length (fun _ => List.ofFn id)).map fun v => (b,v)

theorem enumerable (s : State table) : s ∈ states table := by
  refine List.mem_flatMap.mpr ⟨s.1,by cases s.1 <;> simp,List.mem_map.mpr ⟨s.2,?_,rfl⟩⟩
  exact (Decision.mem_tuples _ _).mpr fun _ => List.mem_ofFn.mpr ⟨_,rfl⟩

def initial : State table := (true,fun _ => 0)

def cut (n : Nat) : Counter table := ⟨min (limit table) n,Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

def step (a : Profile r) (s : State table) : State table :=
  (decide (a ∈ book table) && s.1,fun j =>
    if a = (book table).get j then cut table ((s.2 j).val + 1) else s.2 j)

def read (xs : List X) (f : X → Profile r) : State table :=
  xs.foldr (fun x s => step table (f x) s) (initial table)

theorem valid (xs : List X) (f : X → Profile r) :
    (read table xs f).1 = true ↔ ∀ a ∈ xs.map f, a ∈ book table := by
  induction xs with
  | nil => simp [read,initial]
  | cons x xs ih =>
    change (decide (f x ∈ book table) && (read table xs f).1) = true ↔ _
    simp [ih]

theorem register (xs : List X) (f : X → Profile r) (j : Idx table) :
    ((read table xs f).2 j).val = min (limit table) (count xs f ((book table).get j)) := by
  induction xs with
  | nil => simp [read,initial,count,fiber]
  | cons x xs ih =>
    change ((step table (f x) (read table xs f)).2 j).val = _
    by_cases h : f x = (book table).get j
    · simp only [step,h,if_pos,cut,ih,count,fiber,List.filter_cons,decide_true,List.length_cons]
      omega
    · simp only [step,h,if_false,cut,ih,count,fiber,List.filter_cons,decide_false,Bool.false_eq_true]

def test (s : State table) (xs : Packet r) : Bool :=
  s.1 && (List.ofFn (id : Idx table → _)).all fun j =>
    let a := count xs Prod.fst ((book table).get j)
    let b := (s.2 j).val
    decide (a ≤ b) && decide (a = 0 → b = 0)

theorem absent {xs : Packet r} (mem : xs ∈ table)
    {a : Profile r} (out : a ∉ book table) : count xs Prod.fst a = 0 := by
  apply (missing ..).mpr
  intro h
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp h
  exact out ((Fixed.dedup_mem ..).mpr (List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨_,mem,m⟩,rfl⟩))

variable (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def scan := read table P.xs.items (profile P)

theorem test_iff {xs : Packet r} (mem : xs ∈ table) :
    test table (scan table P) xs = true ↔ applicable P xs = true := by
  simp only [test,scan,Bool.and_eq_true,valid,List.all_eq_true,register,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,h⟩
    rw [test_clipped P mem]
    intro a
    by_cases inside : a ∈ book table
    · obtain ⟨j,rfl⟩ := List.mem_iff_get.mp inside
      exact h _ (List.mem_ofFn.mpr ⟨_,rfl⟩)
    · have zero := (missing P.xs.items (profile P) a).mpr (fun m => inside (ok _ m))
      simp [More,absent table mem inside,clipped,number,zero]
  · intro h
    constructor
    · intro a m
      apply Classical.byContradiction
      intro out
      have z := ((fits_iff ..).mp h a).2 (absent table mem out)
      exact (missing ..).mp z m
    · exact fun j _ => (test_clipped P mem).mp h _

/-- A finite-state decision procedure on the stream of profiles,
    after checking field indices that K omits. -/
def run := clear P && table.any (test table (scan table P))

theorem agrees : run table P = true ↔ (pick P table).isSome = true := by
  rw [run,Bool.and_eq_true,clear_iff,List.any_eq_true,present]
  exact and_congr_right fun _ => exists_congr fun _ =>
    and_congr_right fun mem => test_iff table P mem

theorem correct {d : Nat} (B : Basis r d table)
    (sep : Restricted.NoCross P) (ht : Restricted.Bounded P d)
    (syms : Roster S) (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    run table P = true ↔ Core.Inhabits P syms Γ inv :=
  (agrees table P).trans (inhabits P B sep ht syms Γ inv)

end JCA.LocalSlots.Machine
