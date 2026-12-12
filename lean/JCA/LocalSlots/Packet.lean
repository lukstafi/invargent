import JCA.LocalSlots.Fiber
import JCA.LocalSlots.Finite

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

abbrev Entry (r : S → Nat) := Profile r × Pattern (wire r) Nat
abbrev Packet (r : S → Nat) := List (Entry r)

variable (P : Program r X) [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]

def entry (q : X → P.Term Nat) (x : X) : Entry r :=
  (profile P x,(save P).term (q x))

def packet (q : X → P.Term Nat) : Packet r := P.xs.items.map (entry P q)

attribute [local instance] Decision.termEq

variable [DecidableEq S] (M : Program r Y)
    [∀ i, DecidableEq (M.β i)] [∀ i, DecidableEq (M.γ i)]

def Extends := Below P.xs.items (profile P) M.xs.items (profile M)

def applicable (xs : Packet r) := fits xs Prod.fst M.xs.items (profile M)

theorem applicable_iff (q : X → P.Term Nat) :
    applicable M (packet P q) = true ↔ Extends P M := by
  rw [applicable,fits_iff,Extends,packet]
  exact below_map _ _ (fun _ => rfl)

variable [DecidableEq Y]

def fetch (xs : Packet r) (y : Y) : Entry r :=
  let i := profile M y
  let j := (fiber M.xs.items (profile M) i).idxOf y
  reuse (fiber xs Prod.fst i) j (i,hole 0)

def assemble (xs : Packet r) (y : Y) := (load M).term (fetch M xs y).2

namespace Packet
variable {xs : Packet r}

theorem all_used (h : applicable M xs = true) (x : Entry r) (mem : x ∈ xs) :
    ∃ y, fetch M xs y = x ∧ x.1 = profile M y := by
  have m : x ∈ fiber xs Prod.fst x.1 := member.mpr ⟨mem,rfl⟩
  obtain ⟨j,lt,e⟩ := List.mem_iff_getElem.mp m
  have rel := (fits_iff ..).mp h
  obtain ⟨y,_,eq,get⟩ := recovers M.xs.unique (profile M) (Nat.lt_of_lt_of_le lt (rel x.1).1)
  refine ⟨y,?_,eq.symm⟩
  unfold fetch
  dsimp only
  rw [get,eq]
  exact reuse_at j _ (List.getElem?_eq_some_iff.mpr ⟨lt,e⟩)

theorem taken (h : applicable M xs = true) (y : Y) :
    fetch M xs y ∈ xs ∧ (fetch M xs y).1 = profile M y := by
  have pos : 0 < count xs Prod.fst (profile M y) := by
    apply Nat.pos_of_ne_zero
    intro z
    exact (missing ..).mp (((fits_iff ..).mp h _).2 z)
      (List.mem_map.mpr ⟨y,M.xs.complete _,rfl⟩)
  exact member.mp (show fetch M xs y ∈ fiber xs Prod.fst (profile M y) from reuse_in _ _ pos)

end Packet

theorem copies (q : X → P.Term Nat) (h : applicable M (packet P q) = true) :
    Copies P M (fun x => (load M).term ((save P).term (q x)))
      (assemble M (packet P q)) := by
  constructor
  · intro x
    obtain ⟨y,get,eq⟩ := Packet.all_used M h (entry P q x)
      (List.mem_map.mpr ⟨x,P.xs.complete x,rfl⟩)
    exact ⟨y,eq,by rw [assemble,get]; rfl⟩
  · intro y
    obtain ⟨mem,eq⟩ := Packet.taken M h y
    obtain ⟨x,_,same⟩ := List.mem_map.mp mem
    rw [← same] at eq
    exact ⟨x,eq,by rw [assemble,← same]; rfl⟩

theorem duplicate {q : X → P.Term Nat} (h : Extends P M)
    (sep : Restricted.NoCross P) (ok : Restricted.Accept P q)
    (apart : Restricted.NoCross M) (hidden : Clear M) :
    Restricted.Accept M (assemble M (packet P q)) :=
  replicate P M sep ok apart hidden (copies P M q ((applicable_iff _ _ _).mpr h))

end JCA.LocalSlots
