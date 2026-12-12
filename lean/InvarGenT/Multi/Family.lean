import InvarGenT.Multi.Double
import InvarGenT.Multi.Sharp

namespace InvarGenT.Lattice.Multi.Double
open Chain

/-- The n-link Horn path with k guarding bits. The number of
    comparisons stays at n+1 as k grows. -/
def family (n : Nat) : Nat → Task plain
  | 0 => path n
  | k+1 => wrap (family n k)

theorem counts (n k : Nat) :
    (family n k).hidden.length = k+n ∧ (family n k).goals.length = n+1 := by
  induction k with
  | zero => simp [family,path]
  | succ k ih => simp [family,wrap,ih,Nat.succ_add]

theorem empty (n k : Nat) (x : Name) : (family n k).scope x = [] := by
  cases k <;> rfl

theorem even (n k : Nat) (x : Name) (m : x ∈ (family n k).hidden) : ∃ i, x = out i := by
  induction k generalizing x with
  | zero =>
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    exact ⟨i,rfl⟩
  | succ k ih =>
    rcases List.mem_cons.mp m with rfl | tail
    · exact ⟨0,rfl⟩
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp tail
    obtain ⟨i,rfl⟩ := ih y my
    exact ⟨i+1,by simp [out,Nat.mul_add]⟩

theorem impossible (n k : Nat) (r : Reading) : ¬(family n k).Solvable r := by
  induction k with
  | zero => exact Chain.impossible n r
  | succ k ih => exact fun yes => ih (reflects yes)

theorem many (n k : Nat) : Fits (family n k) (2^k * (n+1)) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    exact fun _ h => proper (Nat.le_of_lt_succ h)
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc]
    exact doubles (empty n k) ih

def first (k : Nat) (x : Name) := decide (x < 2*k)

theorem raised_width (D : Task plain) (k : Nat) (t : Tree plain) :
    ((wrap D).freeze (first (k+1))).width .low (raise t) =
      (D.freeze (first k)).width .low t := by
  induction t with
  | name x =>
    have h : first (k+1) (x+2) = first k x := by
      simp [first,Nat.mul_add]
    simp [raise,Task.width,Task.freeze,shifted,h]
  | meet | join => simp_all [raise,Task.width]
  | _ => rfl

theorem frozen (n k : Nat) : ((family n k).freeze (first k)).horn .low := by
  induction k with
  | zero =>
    have eq : (family n 0).freeze (first 0) = path n := by
      have all (xs : List Name) : xs.filter (fun _ => true) = xs := by induction xs <;> simp_all
      simp [Task.freeze,family,first,all]
    rw [eq]
    exact (Chain.horn n).1
  | succ k ih =>
    rw [Task.horn,List.all_eq_true] at ih ⊢
    intro q m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
    have zero : 0 ∉ ((wrap (family n k)).freeze (first (k+1))).hidden := by
      simp [Task.freeze,first]
    have one : 1 ∉ ((wrap (family n k)).freeze (first (k+1))).hidden := by
      simp [Task.freeze,wrap]
    simpa only [guard,family,Task.width,raised_width,if_neg zero,if_neg one,
      Nat.max_self,Nat.add_zero] using ih e me

theorem size (n k : Nat) : (family n k).cells.length ≤ k+n := by
  let D := family n k
  apply Nat.le_trans D.scope_bound
  have count : D.active.length ≤ k+n := by
    apply Nat.le_trans (unique_length _)
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (counts n k).1)
  have one (x : Name) : plain.worlds.length * 2^(D.visible x).length = 1 := by
    simp [D,Task.visible,Task.available,empty,unique]
    rfl
  simp only [one,List.map_const',List.sum_replicate_nat,Nat.mul_one]
  exact count

def plan (n k : Nat) : Task.Plan plain := (.low,(family n k).pins (first k))

theorem valid (n k : Nat) : (family n k).Valid (plan n k) :=
  (family n k).freeze_valid _ (frozen n k)

theorem pin_count (n k : Nat) : (plan n k).2.length ≤ k := by
  let D := family n k
  let fixed (i : Nat) : Cell plain := ⟨out i,plain.empty,[]⟩
  have len : ((List.range k).map fixed).length = k := by simp
  apply Nat.le_trans _ (Nat.le_of_eq len)
  apply nodup_size (List.Pairwise.filter _ D.cells_nodup)
  intro c mc
  obtain ⟨mem,bound⟩ := List.mem_filter.mp mc
  obtain ⟨x,hx,v,_,rfl⟩ := (D.mem_cells _).mp mem
  obtain ⟨i,rfl⟩ := even _ _ x ((D.mem_active _).mp hx).1
  change first k (out i) at bound
  have lt : i < k := by simp only [first,out,decide_eq_true_eq] at bound; change 2*i < 2*k at bound; omega
  have world : v.w = plain.empty := by
    apply Subtype.ext
    apply BitVec.eq_of_getMsbD_eq
    intro j hj
    exact (Nat.not_lt_zero j hj).elim
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,by
    simp [fixed,Task.cell,D,world,Task.visible,Task.available,empty,unique]⟩

end InvarGenT.Lattice.Multi.Double
