import JCA.Maximal.Matcher
import JCA.Decision.Enumerate

namespace JCA.Maximal
open Pattern Certificate Thesis.Tuples

variable {S X Y : Type} {rank : S → Nat} {n : Nat}

/-- Count leaf positions in the expanded seed. A nullary node has one. -/
def leaves : Pattern rank X → Nat
  | .hole _ => 1
  | .node g args => max 1 (sum (names (rank g)) fun i => leaves (args i))

theorem positive (p : Pattern rank X) : 1 ≤ leaves p := by
  cases p with
  | hole => exact Nat.le_refl _
  | node => exact Nat.le_max_left ..

theorem leaves_sub (σ : X → Pattern rank Y) (p : Pattern rank X) :
    leaves p ≤ leaves (p.sub σ) := by
  induction p with
  | hole => exact positive _
  | node g args ih =>
    rw [sub,leaves,leaves]
    exact Nat.max_le.mpr ⟨Nat.le_max_left ..,
      Nat.le_trans (sum_mono (fun i _ => ih i)) (Nat.le_max_right ..)⟩

theorem sum_names (f : Fin n → Nat) : sum (names n) f = (List.ofFn f).sum := by
  rw [sum,names,ofFn_map]

theorem leaves_size (p : Pattern rank X) : leaves p ≤ size p := by
  induction p with
  | hole => exact Nat.le_refl _
  | node g args ih =>
    rw [leaves]
    apply Nat.max_le.mpr
    refine ⟨size_pos _,?_⟩
    apply Nat.le_trans (sum_mono (fun i _ => ih i))
    rw [sum_names,size]
    exact Nat.le_succ _

theorem flatten_length {f : Fin n → List X} :
    (List.ofFn f).flatten.length = sum (names n) (fun i => (f i).length) := by
  rw [sum_names]
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.flatten_cons,List.length_append,List.sum_cons]
    rw [ih]

theorem vars_leaves (p : Pattern rank X) : p.vars.length ≤ leaves p := by
  induction p with
  | hole => exact Nat.le_refl _
  | node g args ih =>
    rw [vars,flatten_length,leaves]
    exact Nat.le_trans (sum_mono (fun i _ => ih i)) (Nat.le_max_right ..)

def width (P : Maximal.Tuple rank n X) := sum (names n) (fun i => leaves (P i))

theorem width_le (P : Maximal.Tuple rank n X) :
    width P ≤ nodes (names n) P := sum_mono (fun i _ => leaves_size (P i))

theorem holes_bound (P : Maximal.Tuple rank n X) : (holes (names n) P).length ≤ width P := by
  unfold width holes
  generalize names n = is
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.length_append,sum_cons]
    exact Nat.add_le_add (vars_leaves _) ih

theorem height_sub (σ : X → Pattern rank Y) (p : Pattern rank X) :
    Decision.height p ≤ Decision.height (p.sub σ) := by
  induction p with
  | hole x =>
    cases e : σ x <;> simp [sub,e,Decision.height]
  | node g args ih =>
    simp only [sub,Decision.height,Nat.succ_le_succ_iff]
    apply max_le
    intro v m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact Nat.le_trans (ih i) (le_max (List.mem_ofFn.mpr ⟨i,rfl⟩))

/-- Every generalization has at most the seed's height at each position,
    at most its number of nodes, and at most one parameter occurrence per
    seed leaf. -/
theorem bounds (A : Alphabet rank) (P : Maximal.Tuple rank n X)
    (Q : Maximal.Tuple rank n Y) (above : Above (inst P) (inst Q)) :
    (∀ i, Decision.height (P i) ≤ Decision.height (Q i)) ∧
    nodes (names n) P ≤ nodes (names n) Q ∧
    (holes (names n) P).length ≤ width Q := by
  obtain ⟨σ,eq⟩ := (match_iff A P Q).mp above
  rw [← funext eq]
  refine ⟨fun i => height_sub _ _,?_,Nat.le_trans (holes_bound P)
    (sum_mono (fun i _ => leaves_sub _ _))⟩
  rw [nodes_sub]
  exact Nat.le_add_right _ _

end JCA.Maximal
