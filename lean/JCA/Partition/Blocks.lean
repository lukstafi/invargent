import JCA.Partition.Count

namespace JCA.Partition
variable {X Y : Type} {n : Nat}

def names (n : Nat) : List (Fin n) := List.ofFn id

@[simp] theorem mem_names (i : Fin n) : i ∈ names n :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

@[simp] theorem names_size (n : Nat) : (names n).length = n := by simp [names]

theorem names_nd (n : Nat) : (names n).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt
  unfold names
  rw [List.getElem_ofFn,List.getElem_ofFn]
  exact fun eq => Nat.ne_of_lt lt (congrArg Fin.val eq)

theorem nd_map {xs : List X} {f : X → Y} (nd : xs.Nodup)
    (inj : ∀ x y, f x = f y → x = y) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (inj _ _ eq)) nd)

theorem constant_sum (xs : List X) (c : Nat) : (xs.map (fun _ => c)).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.succ_mul,Nat.add_comm]

/-- A family of consecutive variable blocks or equation blocks. -/
structure Slot (w : Fin n → Nat) where
  row : Fin n
  pos : Fin (w row)
deriving DecidableEq

variable {w : Fin n → Nat}

def row (w : Fin n → Nat) (i : Fin n) : List (Slot w) :=
  (names (w i)).map (Slot.mk i)

def slots (w : Fin n → Nat) := (names n).flatMap (row w)

@[simp] theorem mem_row (s : Slot w) (i : Fin n) : s ∈ row w i ↔ s.row = i := by
  obtain ⟨j,p⟩ := s
  constructor
  · intro h
    obtain ⟨k,_,eq⟩ := List.mem_map.mp h
    exact (congrArg Slot.row eq).symm
  · intro h
    change j = i at h
    subst i
    exact List.mem_map.mpr ⟨p,mem_names p,rfl⟩

@[simp] theorem mem_slots (s : Slot w) : s ∈ slots w :=
  List.mem_flatMap.mpr ⟨s.row,mem_names _,(mem_row _ _).mpr rfl⟩

theorem slots_nd (w : Fin n → Nat) : (slots w).Nodup := by
  have each (i) : (row w i).Nodup := by
    apply nd_map (names_nd _)
    intro x y h
    cases h
    rfl
  suffices ∀ is : List (Fin n), is.Nodup → (is.flatMap (row w)).Nodup from
    this (names n) (names_nd _)
  intro is
  induction is with
  | nil => simp
  | cons i is ih =>
    intro h
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons]
    apply List.pairwise_append.mpr
    refine ⟨each i,ih nd,?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨j,mem,here⟩ := List.mem_flatMap.mp hb
    exact fresh (by rwa [← (mem_row a i).mp ha,(mem_row a j).mp here])

@[simp] theorem row_size (w : Fin n → Nat) (i : Fin n) :
    (row w i).length = w i := by simp [row]

theorem slots_size (w : Fin n → Nat) :
    (slots w).length = ((names n).map w).sum := by simp [slots,List.length_flatMap]

@[simp] theorem rectangle_size (n c : Nat) :
    (slots (fun _ : Fin n => c)).length = n * c := by
  rw [slots_size,constant_sum,names_size]

theorem extra_size (w : Fin n → Nat) :
    (slots (fun i => w i + 1)).length = ((names n).map w).sum + n := by
  have h (xs : List (Fin n)) :
      (xs.map (fun i => w i + 1)).sum = (xs.map w).sum + xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,List.length_cons]; omega
  rw [slots_size,h,names_size]

theorem lookup [DecidableEq X] {x : X} {xs : List X} (mem : x ∈ xs) :
    xs[xs.idxOf x]'(List.idxOf_lt_length mem) = x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    by_cases eq : a = x
    · subst x; simp
    · have tail := (List.mem_cons.mp mem).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons,show (a == x) = false from beq_eq_false_iff_ne.mpr eq] using ih tail

theorem index_inj [DecidableEq X] {x y : X} {xs : List X} (hx : x ∈ xs) (hy : y ∈ xs)
    (eq : xs.idxOf x = xs.idxOf y) : x = y := by
  have same := lookup hx
  simp only [eq] at same
  exact same.symm.trans (lookup hy)

theorem index_at [DecidableEq X] {xs : List X} (nd : xs.Nodup) (i : Nat) (hi : i < xs.length) :
    xs.idxOf xs[i] = i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases i with
    | zero => simp
    | succ i =>
      have hi' : i < xs.length := Nat.lt_of_succ_lt_succ hi
      have ne : a ≠ xs[i] := fun eq => fresh (eq.symm ▸ List.getElem_mem hi')
      simp [List.idxOf_cons,show (a == xs[i]) = false from beq_eq_false_iff_ne.mpr ne,ih tail i hi']

end JCA.Partition
