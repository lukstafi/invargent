import JCA.BitPins.Reverse

namespace JCA.BitPins
open Pattern LinearExamples
open Partition (Instance names names_size constant_sum)
variable {S : Type} {rank : S → Nat} (M : Markers rank) (R : Instance)

theorem base_nodes : M.base.nodes = 1 := by
  rw [Markers.base,Tree.nodes]
  have nil (f : Fin (rank M.a) → Nat) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,M.nullary])
  rw [nil]; rfl

private theorem ones (k : Nat) : (List.ofFn fun _ : Fin k => 1).sum = k := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ,List.sum_cons,ih,Nat.add_comm]

theorem pin_nodes (x : Bool) : (M.pin x).nodes ≤ rank M.b + 1 := by
  cases x with
  | false => rw [Markers.pin,base_nodes]; omega
  | true => simp [Markers.pin,Tree.nodes,base_nodes,ones]

theorem row_weight (e : Example rank R) (m : e ∈ samples M R) :
    weight (names R.width) e ≤ R.width * (rank M.b + 1) := by
  have le (x : R.Var) : Colouring.size (e x) ≤ rank M.b + 1 := by
    rcases partial_ground M R e m x with eq | ⟨u,eq⟩
    · rw [eq,Colouring.size]; omega
    · rw [eq,Colouring.size_lift]; exact pin_nodes M u
  have h := total (names R.width) (fun x => Colouring.size (e x)) (fun _ => rank M.b + 1) le
  rw [constant_sum,names_size] at h
  exact h

theorem volume_bound :
    volume (names R.width) (samples M R) ≤ (samples M R).length * (R.width * (rank M.b+1)) := by
  suffices ∀ es : Samples rank R.Var R.Var, es ⊆ samples M R →
      volume (names R.width) es ≤ es.length * (R.width * (rank M.b+1))
      from this _ (List.Subset.refl _)
  intro es
  induction es with
  | nil => intro; simp [volume]
  | cons e es ih =>
    intro sub
    rw [volume,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun _ h => sub (.tail _ h)) (row_weight M R e (sub (.head _)))

theorem row_size (rank : S → Nat) :
    Colouring.total R.width (R.D rank) (R.C rank) =
      R.width + 3*((R.D rank).length + (R.C rank).length) := by
  have fee (e : Eqn rank R.Var) (h : e ∈ R.D rank ∨ e ∈ R.C rank) :
      Colouring.size e.lhs + Colouring.size e.rhs = 2 := by
    obtain ⟨x,y,rfl⟩ := R.no_symbols rank h
    rfl
  have body (es : Constraint rank R.Var) (sub : ∀ e ∈ es, e ∈ R.D rank ∨ e ∈ R.C rank) :
      Colouring.written es = es.length*2 := by
    rw [Colouring.written,List.map_congr_left (g := fun _ => 2) (fun e m => fee e (sub e m))]
    exact constant_sum es _
  rw [Colouring.total,body _ (fun _ h => .inl h),body _ (fun _ h => .inr h)]
  omega

/-- Count coordinates, equations, example headers and all written
    pattern nodes, including every blank. -/
def size := Colouring.total R.width (R.D rank) (R.C rank) +
  ((samples M R).length + volume (names R.width) (samples M R))

def unary := ((names R.items).map R.weight).sum + R.items

theorem depth_mono {n k : Nat} (le : n ≤ k) : depth n ≤ depth k :=
  (depth_iff ..).mpr (Nat.lt_of_le_of_lt le ((depth_iff ..).mp (Nat.le_refl _)))

variable {R} (promise : R.Three)
include promise

theorem size_bound :
    size M R ≤ (4*unary R+1) * (3 + (depth (4*unary R)+1)*(rank M.b+1)) := by
  let n := 4*unary R
  have rows : R.width + (R.D rank).length + (R.C rank).length ≤ n :=
    (promise.size rank).2.2
  have w : R.width ≤ n := by omega
  have k : (samples M R).length ≤ depth n + 1 := by
    rw [sample_count]
    exact Nat.succ_le_succ (depth_mono (Nat.le_trans (Nat.le_add_right _ _) w))
  rw [size,row_size,Nat.mul_add (4*unary R+1)]
  apply Nat.add_le_add (by change _ ≤ (n+1)*3; omega)
  apply Nat.le_trans (Nat.add_le_add_left (volume_bound M R) _)
  have q : 1 + R.width*(rank M.b + 1) ≤ (n+1)*(rank M.b + 1) := by
    have := Nat.mul_le_mul_right (rank M.b+1) w
    rw [Nat.succ_mul]
    omega
  rw [Nat.mul_left_comm (4*unary R+1)]
  have h := Nat.mul_le_mul k q
  rw [Nat.mul_add,Nat.mul_one] at h
  exact h

theorem degree : size M R ≤ 16*(rank M.b+4)*(unary R+1)^2 := by
  apply Nat.le_trans (size_bound M promise)
  let k := 4*unary R+1
  have h : 3 + (depth (4*unary R)+1)*(rank M.b+1) ≤ k*(rank M.b+4) := by
    have t : (depth (4*unary R)+1)*(rank M.b+1) ≤ k*(rank M.b+1) :=
      Nat.mul_le_mul_right (rank M.b+1) (Nat.succ_le_succ (depth_le (4*unary R)))
    rw [show rank M.b+4 = rank M.b+1+3 by omega,Nat.mul_add k]
    unfold k at *
    omega
  apply Nat.le_trans (Nat.mul_le_mul_left _ h)
  change k*(k*(rank M.b+4)) ≤ _
  rw [← Nat.mul_assoc,← Nat.pow_two,Nat.mul_right_comm 16,← show 4^2 = 16 by rfl,← Nat.mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold k; omega) _)

end JCA.BitPins
