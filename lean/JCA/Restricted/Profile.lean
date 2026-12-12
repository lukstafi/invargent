import JCA.Restricted.Image

namespace JCA.Restricted
open Programs Pattern

variable {S X H : Type} {r : S → Nat} (P : Program r X)

def bounded (n : Nat) :=
  [false,true].all fun i =>
    (P.xs.items.all fun x => decide (Decision.height (P.K i x) ≤ n)) &&
    (P.beta i).items.all fun y => decide (Decision.height (P.U i y) ≤ n)

theorem bounded_iff (n : Nat) : bounded P n = true ↔ Bounded P n := by
  simp [bounded,Bounded,P.xs.complete,(P.beta _).complete,Bool.forall_bool]

def separate [DecidableEq X] [DecidableEq H] (xs : Roster X) (Q : X → Pattern r H) :=
  xs.items.all fun x => xs.items.all fun y =>
    (Q x).vars.all fun v => decide (v ∈ (Q y).vars → x = y)

theorem separate_iff [DecidableEq X] [DecidableEq H] (xs : Roster X) (Q : X → Pattern r H) :
    separate xs Q = true ↔ ∀ x y v, occurs v (Q x) → occurs v (Q y) → x = y := by
  simp only [separate,List.all_eq_true,xs.complete,forall_const,decide_eq_true_eq,mem_vars]

def noCross [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)] :=
  [false,true].all fun i => separate P.xs (P.K i) && separate (P.beta i) (P.U i)

theorem noCross_iff [DecidableEq X] [∀ i, DecidableEq (P.β i)] [∀ i, DecidableEq (P.γ i)] :
    noCross P = true ↔ NoCross P := by
  simp [noCross,separate_iff,NoCross,Bool.forall_bool]

private theorem contained (t : Pattern r H) (y : H) (h : occurs y t) :
    occurs y (P.extend.term t) := by
  induction t with
  | hole => exact h
  | node s args ih =>
    obtain ⟨j,e⟩ := h
    exact ⟨j,ih j e⟩

private theorem apart (xs : List X) (Q : X → Pattern r H) (h : Linear xs Q)
    (x y : X) (a : x ∈ xs) (b : y ∈ xs) (v : H)
    (hx : occurs v (Q x)) (hy : occurs v (Q y)) : x = y := by
  induction xs with
  | nil => cases a
  | cons z zs ih =>
    rw [Linear,List.flatMap_cons,List.Nodup,List.pairwise_append] at h
    have disj := h.2.2
    rcases List.mem_cons.mp a with rfl|ha <;> rcases List.mem_cons.mp b with rfl|hb
    · rfl
    · exact (disj v ((mem_vars ..).mpr hx) v
        (List.mem_flatMap.mpr ⟨_,hb,(mem_vars ..).mpr hy⟩) rfl).elim
    · exact (disj v ((mem_vars ..).mpr hy) v
        (List.mem_flatMap.mpr ⟨_,ha,(mem_vars ..).mpr hx⟩) rfl).elim
    · exact ih h.2.1 ha hb

theorem independent_apart (lin : Independent P) : NoCross P := by
  intro i
  constructor
  · intro x y v h k
    exact apart _ _ (lin i).1 _ _ (P.xs.complete x) (P.xs.complete y) _
      (contained P _ v h) (contained P _ v k)
  · intro x y v h k
    exact apart _ _ (lin i).2 _ _ ((P.beta i).complete x) ((P.beta i).complete y) _
      (contained P _ v h) (contained P _ v k)

theorem noCross_independent (a : Residual P) : NoCross P ↔ Independent P :=
  ⟨a.independent,independent_apart P⟩

end JCA.Restricted
