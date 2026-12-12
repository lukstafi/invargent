import JCA.LocalSlots.Overlay
import JCA.LocalSlots.Queries

namespace JCA.LocalSlots.Linear
open Programs Pattern Branching Restricted

variable {S X H B : Type} {r : S → Nat} (P : Program r X) {d : Nat}

def words (r : S → Nat) (syms : Roster S) (d : Nat) :=
  Decision.terms (wire r) (Learn.letters syms) (List.range (names r syms d).length) (d+d)

def pool (r : S → Nat) (syms : Roster S) (d : Nat) :=
  (catalog r syms d).flatMap fun i => (words r syms d).map (Prod.mk i)

/-- The number of possible pairs of a profile and a scheme term.
    The same pair need occur only once in a certificate. -/
def cutoff (r : S → Nat) (syms : Roster S) (d : Nat) := (pool r syms d).length

def age (r : S → Nat) (syms : Roster S) (d : Nat) :=
  max (cutoff r syms d) (max (d+d) (names r syms d).length)

attribute [local instance] Decision.termEq
variable [DecidableEq S] (syms : Roster S)

theorem compact (lin : Independent P) (ht : Bounded P d) {q : X → P.Term H} (ok : Accept P q) :
    ∃ p : X → P.Term Nat, Accept P p ∧ ∀ x, (save P).term (p x) ∈ words r syms d := by
  obtain ⟨s,yes,cut⟩ := shorten P lin ok
  obtain ⟨c,b,h⟩ := merge P syms (fun i => (lin i).1) (fun i => (ht i).1) yes
  refine ⟨_,h,fun x => ?_⟩
  rw [words,Decision.mem_terms (Learn.all_letters syms),Decision.height_iff,← Frames.sub_term]
  constructor
  · exact Nat.le_trans (Nat.le_of_eq (Wide.rename_height _ c)) (cut_bound P ht x (cut x))
  · intro z o
    obtain ⟨y,_,e⟩ := (occurs_sub ..).mp o
    rw [show z = c y from e]
    exact List.mem_range.mpr (b y)

variable {xs : Packet r}

theorem dedup_valid (ok : Packet.Valid xs) : Packet.Valid (Fixed.dedup xs) := by
  simpa only [Packet.Valid,Packet.Pass,Fixed.dedup_mem] using ok

theorem dedup_below (xs : Packet r) : Learn.BelowPacket (Fixed.dedup xs) xs := by
  intro i
  constructor
  · have h : (fiber (Fixed.dedup xs) Prod.fst i).Nodup :=
      (Fixed.dedup_unique xs).sublist List.filter_sublist
    apply Thesis.Tuples.length_bound h
    intro x m
    obtain ⟨mem,e⟩ := member.mp m
    exact member.mpr ⟨(Fixed.dedup_mem ..).mp mem,e⟩
  · simp [missing]

theorem within (h : ∀ x ∈ xs, x ∈ pool r syms d) :
    Learn.budget (Fixed.dedup xs) ≤ age r syms d := by
  apply Nat.max_le.mpr
  constructor
  · apply Nat.le_trans _ (Nat.le_max_left ..)
    exact Thesis.Tuples.length_bound (Fixed.dedup_unique _) (fun _ m => h _ ((Fixed.dedup_mem ..).mp m))
  · apply Nat.le_trans _ (Nat.le_max_right ..)
    apply max_le
    intro _ m
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,_,hw⟩ := List.mem_flatMap.mp (h _ ((Fixed.dedup_mem ..).mp mx))
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp hw
    rw [words,Decision.mem_terms (Learn.all_letters syms),Decision.height_iff] at mq
    refine Nat.max_le.mpr ⟨Nat.le_trans mq.1 (Nat.le_max_left ..),?_⟩
    apply Nat.le_trans _ (Nat.le_max_right ..)
    apply max_le
    intro _ ma
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp ma
    exact List.mem_range.mp (mq.2 z ((mem_vars ..).mp mz))

variable [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

theorem packet_small (lin : Independent P) (ht : Bounded P d)
    {q : X → P.Term H} (ok : Accept P q) :
    ∃ xs : Packet r, Learn.Good (catalog r syms d) xs ∧
      Learn.budget xs ≤ age r syms d ∧ applicable P xs = true := by
  obtain ⟨p,yes,h⟩ := compact P syms lin ht ok
  have over : ∀ x ∈ packet P p, x ∈ pool r syms d := by
    intro x m
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_flatMap.mpr ⟨_,finite r syms d P ht j,List.mem_map.mpr ⟨_,h j,rfl⟩⟩
  refine ⟨_,⟨dedup_valid (Packet.valid P (independent_apart P lin) yes),?_⟩,
    within syms over, Learn.fits_program P (dedup_below _)⟩
  intro x m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ((Fixed.dedup_mem ..).mp m)
  exact finite r syms d P ht j

end JCA.LocalSlots.Linear
