import JCA.LocalSlots.Solve

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

def vocabulary (table : List (Packet r)) := table.flatten.map Prod.snd

def ceiling (table : List (Packet r)) :=
  ((vocabulary table).map Decision.height).foldr max 0

theorem height_load (P : Program r X) (p : Pattern (wire r) H) :
    Decision.height ((load P).term p) = Decision.height p := by
  induction p with
  | hole => rfl
  | node s f ih =>
    rcases s with s|(_|_) <;>
      simp only [load,Frames.term,sub,Decision.height] at * <;> simp only [ih] <;> rfl

/-- A bound on the height of each inferred public index. No condition
    on the number of parameters, or on the use of the new symbols. -/
def HeightBound (r : S → Nat) (d k : Nat) :=
  ∀ {X H : Type} (P : Program r X), Restricted.NoCross P → Restricted.Bounded P d →
    ∀ q : X → P.Term H, Restricted.Accept P q →
    ∃ (Z : Type) (p : X → P.Term Z), Restricted.Accept P p ∧ ∀ x, Decision.height (p x) ≤ k

def Dictionary (r : S → Nat) (d : Nat) (words : List (Pattern (wire r) Nat)) :=
  ∀ {X H : Type} (P : Program r X), Restricted.NoCross P → Restricted.Bounded P d →
    ∀ q : X → P.Term H, Restricted.Accept P q →
    ∃ p : X → Pattern (wire r) Nat, (∀ x, p x ∈ words) ∧
      Restricted.Accept P (fun x => (load P).term (p x))

variable [DecidableEq S] {d : Nat} {table : List (Packet r)}
attribute [local instance] Decision.termEq

theorem used (P : Program r X) [DecidableEq X]
    [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)]
    {xs} (h : pick P table = some xs) (x : X) :
    (fetch P xs x).2 ∈ vocabulary table := by
  obtain ⟨_,m,f⟩ := picked P h
  have pos : 0 < count xs Prod.fst (profile P x) := by
    apply Nat.pos_of_ne_zero
    intro z
    have e := ((fits_iff ..).mp f _).2 z
    exact (missing ..).mp e (List.mem_map.mpr ⟨x,P.xs.complete x,rfl⟩)
  have mem : fetch P xs x ∈ fiber xs Prod.fst (profile P x) := reuse_in _ _ pos
  exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨_,m,(member.mp mem).1⟩,rfl⟩

theorem dictionary (B : Basis r d table) : Dictionary r d (vocabulary table) := by
  classical
  intro X H P sep ht q ok
  obtain ⟨xs,f⟩ := Option.isSome_iff_exists.mp (complete P B sep ht ok)
  exact ⟨_,used P f,sound P B sep (Option.map_eq_some.mpr ⟨xs,f,rfl⟩)⟩

theorem bounded (B : Basis r d table) : HeightBound r d (ceiling table) := by
  intro X H P sep ht q ok
  obtain ⟨p,mem,yes⟩ := dictionary B P sep ht q ok
  refine ⟨_,_,yes,fun x => ?_⟩
  rw [height_load]
  exact le_max (List.mem_map.mpr ⟨_,mem x,rfl⟩)

omit [DecidableEq S] in
theorem finite_vocabulary (r : S → Nat) (syms : Roster S) (d : Nat) :
    ∃ words, Dictionary r d words := by
  classical
  obtain ⟨_,B⟩ := finite_basis r syms d
  exact ⟨_,dictionary B⟩

omit [DecidableEq S] in
theorem finite_height (r : S → Nat) (syms : Roster S) (d : Nat) :
    ∃ k, HeightBound r d k := by
  classical
  obtain ⟨_,B⟩ := finite_basis r syms d
  exact ⟨_,bounded B⟩

end JCA.LocalSlots
