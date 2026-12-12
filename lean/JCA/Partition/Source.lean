import JCA.Partition.Instance

namespace JCA.Partition
variable {X Y : Type}

theorem sum_add (xs : List X) (f g : X → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

theorem sum_exact (xs : List X) (f : X → Nat) (b : Nat)
    (lower : ∀ x ∈ xs, b ≤ f x) (total : (xs.map f).sum = xs.length*b) :
    ∀ x ∈ xs, f x = b := by
  have size (ys : List X) (ge : ∀ x ∈ ys, b ≤ f x) : ys.length*b ≤ (ys.map f).sum := by
    induction ys with
    | nil => simp
    | cons i ys ih =>
      rw [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_comm]
      exact Nat.add_le_add (ge i (.head _)) (ih fun j mem => ge j (.tail _ mem))
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have endGe : ∀ x ∈ xs, b ≤ f x := fun j h => lower j (.tail _ h)
    have h := size xs endGe
    have k := lower i (.head _)
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at total
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · omega
    · exact ih endGe (by omega) x tail

theorem count_unique [DecidableEq Y] {ys : List Y} {a : Y} (nd : ys.Nodup)
    (mem : a ∈ ys) : (ys.map (fun i => if a = i then 1 else 0)).sum = 1 := by
  induction ys with
  | nil => contradiction
  | cons i ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases eq : a = i
    · subst a
      have no : (ys.map (fun j => if i = j then 1 else 0)) = ys.map (fun _ => 0) := by
        apply List.map_congr_left
        intro j h
        exact if_neg (fun e : i = j => fresh (e.symm ▸ h))
      rw [no,constant_sum,if_pos rfl,Nat.mul_zero]
    · rw [if_neg eq,ih tail ((List.mem_cons.mp mem).resolve_left eq),Nat.zero_add]

theorem count_classes [DecidableEq Y] (xs : List X) (f : X → Y)
    {ys : List Y} (nd : ys.Nodup) (cover : ∀ y, y ∈ ys) :
    (ys.map (fun y => count xs (fun x => f x = y))).sum = xs.length := by
  induction xs with
  | nil => simp [constant_sum]
  | cons x xs ih =>
    have same (y) : count (x :: xs) (fun a => f a = y) =
        (if f x = y then 1 else 0) + count xs (fun a => f a = y) := by
      rw [count_cons]
      split <;> simp_all
    simp only [same,List.length_cons]
    rw [sum_add ys (fun y => if f x = y then 1 else 0)
      (fun y => count xs (fun a => f a = y)),count_unique nd (cover _),ih,Nat.add_comm]

namespace Instance
variable (R : Instance)

def members (f : R.Item → R.Group) (j : R.Group) :=
  (names R.items).filter fun i => decide (f i = j)

def load (f : R.Item → R.Group) (j : R.Group) :=
  ((R.members f j).map R.weight).sum

def Balanced (f : R.Item → R.Group) := ∀ j, R.load f j = R.capacity

def Feasible := ∃ f, R.Balanced f

def bucket (f : R.Item → R.Group) (j : R.Group) :=
  R.tokens.filter fun t => decide (f t.row = j)

@[simp] theorem mem_members (f : R.Item → R.Group) (i) (j) :
    i ∈ R.members f j ↔ f i = j := by simp [members]

@[simp] theorem mem_bucket (f : R.Item → R.Group) (t) (j) :
    t ∈ R.bucket f j ↔ f t.row = j := by simp [bucket,tokens]

theorem bucket_nd (f : R.Item → R.Group) (j) : (R.bucket f j).Nodup :=
  List.Pairwise.filter _ (slots_nd R.weight)

theorem bucket_rows (f : R.Item → R.Group) (j : R.Group) :
    R.bucket f j = (R.members f j).flatMap (row R.weight) := by
  unfold bucket tokens slots members
  induction names R.items with
  | nil => rfl
  | cons i xs ih =>
    rw [List.flatMap_cons,List.filter_append,ih]
    by_cases eq : f i = j
    · rw [List.filter_cons_of_pos (p := fun i => decide (f i = j)) (decide_eq_true eq),List.flatMap_cons]
      congr 1
      apply List.filter_eq_self.mpr
      intro a mem
      exact decide_eq_true ((congrArg f ((mem_row a i).mp mem)).trans eq)
    · rw [List.filter_cons_of_neg (by simp [eq])]
      have none : (row R.weight i).filter (fun t => decide (f t.row = j)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro t mem
        simp [(mem_row t i).mp mem,eq]
      rw [none,List.nil_append]

theorem bucket_size (f : R.Item → R.Group) (j : R.Group) :
    (R.bucket f j).length = R.load f j := by simp [bucket_rows,List.length_flatMap,load]

theorem load_count (f : R.Item → R.Group) (j : R.Group) :
    count R.tokens (fun t => f t.row = j) = R.load f j := by
  rw [← R.bucket_size f j]
  unfold count bucket
  congr 2
  funext t
  apply Bool.eq_iff_iff.mpr
  simp

theorem load_total (f : R.Item → R.Group) :
    ((names R.groups).map (R.load f)).sum = R.groups * R.capacity := by
  have total := count_classes R.tokens (fun t => f t.row) (names_nd R.groups) mem_names
  simp only [load_count] at total
  exact total.trans R.counts.2.2.1

theorem saturate (f : R.Item → R.Group) (lower : ∀ j, R.capacity ≤ R.load f j) :
    R.Balanced f := by
  intro j
  exact sum_exact (names R.groups) (R.load f) _ (fun i _ => lower i)
    (by rw [names_size,R.load_total]) j (mem_names _)

end Instance
end JCA.Partition
