import JCA.Certificate.Bounds
import JCA.Colouring.Base

/- The opposite boundary for input-only premises. When there is just
   one visible input its image G generates the same algebra for all
   outputs. A term generated from G either has no rigid letters or its
   deepest rigid letter is at least as deep as one in G. -/
namespace JCA.Colouring.Single
open Pattern
variable {S X Y R : Type} {rank : S → Nat}

inductive Generated (G : Pattern rank R) : Pattern rank R → Prop
  | copy : Generated G G
  | make (g : S) (args : Fin (rank g) → Pattern rank R)
      (all : ∀ i, Generated G (args i)) : Generated G (.node g args)

theorem ground (G : Pattern rank R) (t : Tree rank) : Generated G (lift t) := by
  induction t with
  | node g args ih => exact .make g _ ih

/-- Count the longest path to a leaf of positive weight. Weight zero
    means that the entire path to this leaf is ignored. -/
def step (a : Nat) := if a = 0 then 0 else a+1
def extent (w : X → Nat) : Pattern rank X → Nat
  | .hole x => w x
  | .node _ args => (List.ofFn fun i => step (extent w (args i))).foldr max 0

theorem child (w : X → Nat) {g : S} (args : Fin (rank g) → Pattern rank X)
    (i : Fin (rank g)) (h : 0 < extent w (args i)) :
    extent w (args i) < extent w (.node g args) := by
  rw [extent]
  have u := @le_max (step (extent w (args i))) (List.ofFn fun j => step (extent w (args j)))
    (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rwa [step,if_neg (Nat.ne_of_gt h)] at u

theorem positive (w : X → Nat) {g : S} (args : Fin (rank g) → Pattern rank X)
    (h : 0 < extent w (.node g args)) : ∃ i, 0 < extent w (args i) := by
  apply Classical.byContradiction
  intro no
  apply Nat.not_le_of_gt h
  rw [extent]
  apply max_le
  intro a mem
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
  have zero := Nat.eq_zero_of_not_pos (fun h => no ⟨i,h⟩)
  simp [step,zero]

theorem monotone {w v : X → Nat} (h : ∀ x, w x ≤ v x) (p : Pattern rank X) :
    extent w p ≤ extent v p := by
  induction p with
  | hole x => exact h x
  | node g args ih =>
    rw [extent]
    apply max_le
    intro a mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    by_cases z : extent w (args i) = 0
    · simp [step,z]
    · have big := child v args i (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero z) (ih i))
      rw [step,if_neg z]
      exact Nat.lt_of_le_of_lt (ih i) big

theorem substitution (w : Y → Nat) (σ : X → Pattern rank Y) (p : Pattern rank X) :
    extent w (p.sub σ) = extent (fun i => extent w (σ i)) p := by
  induction p <;> simp_all [sub,extent]

abbrev Mixed (rank : S → Nat) (X R : Type) := Pattern rank (X ⊕ R)
def depth (p : Pattern rank R) := extent (fun _ => 1) p
def rigid (p : Mixed rank X R) := extent (Sum.elim (fun _ => 0) (fun _ => 1)) p
def fill (β : X → Pattern rank R) (p : Mixed rank X R) := p.sub (Sum.elim β hole)

variable {G : Pattern rank R} {β : X → Pattern rank R}

theorem lower {t : Pattern rank R} (ok : Generated G t) (h : 0 < depth t) :
    depth G ≤ depth t := by
  induction ok with
  | copy => exact Nat.le_refl _
  | make g args _ ih =>
    obtain ⟨i,hi⟩ := positive _ _ h
    exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih i hi) (child _ args i hi))

theorem bounded (β : X → Pattern rank R) (p : Mixed rank X R) :
    rigid p ≤ depth (fill β p) := by
  unfold rigid depth fill
  rw [substitution]
  apply monotone
  rintro (x|r)
  · exact Nat.zero_le _
  · exact Nat.le_refl _

/-- A proper generated insertion inside G is ground. Otherwise it
    would put a rigid letter strictly deeper than any letter in G. -/
theorem preserved (ok : ∀ x, Generated G (β x)) (p : Mixed rank X R)
    (small : depth (fill β p) < depth G) :
    depth (fill β p) = rigid p := by
  induction p with
  | hole z =>
    cases z with
    | inl x =>
      change depth (β x) = 0
      exact Nat.eq_zero_of_not_pos (fun h => Nat.not_le_of_gt small (lower (ok x) h))
    | inr => rfl
  | node g args ih =>
    have eq (i : Fin (rank g)) : depth (fill β (args i)) = rigid (args i) := by
      apply ih
      by_cases h : 0 < depth (fill β (args i))
      · exact Nat.lt_trans (child _ (fun j => fill β (args j)) i h) small
      · exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_of_not_gt h) (Nat.zero_le _)) small
    simp only [depth,rigid,fill] at eq ⊢
    rw [sub,extent,extent]
    simp only [eq]

theorem copied (ok : ∀ x, Generated G (β x)) {g : S}
    {args : Fin (rank g) → Mixed rank X R} (eq : fill β (.node g args) = G) :
    rigid (.node g args) = depth G := by
  have same (i : Fin (rank g)) : depth (fill β (args i)) = rigid (args i) := by
    by_cases h : 0 < depth (fill β (args i))
    · apply preserved ok
      rw [← eq]
      exact child _ (fun j => fill β (args j)) i h
    · exact Nat.le_antisymm (Nat.le_trans (Nat.le_of_not_gt h) (Nat.zero_le _)) (bounded β _)
  rw [← eq]
  simp only [depth,rigid,fill] at same ⊢
  rw [sub,extent,extent]
  simp only [same]

end JCA.Colouring.Single
