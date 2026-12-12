import InvarGenT.Rational.Trees

namespace InvarGenT.Rational

def Signature.paths (S : Signature) : Nat → List (List Nat)
  | 0 => [[]]
  | d+1 =>
    let ps := S.paths d
    ps ++ ps.flatMap fun p => (List.range S.bound).map fun i => i :: p

theorem Signature.nil_path (S : Signature) (d : Nat) : [] ∈ S.paths d := by
  induction d with
  | zero => exact .head _
  | succ _ ih => exact List.mem_append_left _ ih

theorem Signature.paths_mono (S : Signature) {m n : Nat} (h : m ≤ n)
    {p : List Nat} (mem : p ∈ S.paths m) : p ∈ S.paths n := by
  induction h with
  | refl => exact mem
  | step _ ih => exact List.mem_append_left _ ih

theorem Signature.path_step {S : Signature} {d i : Nat} {p : List Nat}
    (m : p ∈ S.paths d) (hi : i < S.bound) : i :: p ∈ S.paths (d+1) :=
  List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨p,m,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩)

theorem Signature.path_tail {S : Signature} {d i : Nat} {p : List Nat}
    (m : i :: p ∈ S.paths d) : p ∈ S.paths d ∧ i < S.bound := by
  induction d with
  | zero => simp [paths] at m
  | succ d ih =>
    rcases List.mem_append.mp m with early|new
    · exact ⟨List.mem_append_left _ (ih early).1,(ih early).2⟩
    · obtain ⟨q,mq,hit⟩ := List.mem_flatMap.mp new
      obtain ⟨j,h,eq⟩ := List.mem_map.mp hit
      cases eq
      exact ⟨List.mem_append_left _ mq,List.mem_range.mp h⟩

variable {S : Signature} {A B : Axis} {d k : Nat}

def Tree.walk (x : Tree S A) : List Nat → Tree S A
  | [] => x
  | i :: p => (x.walk p).child i

abbrev Roots (S : Signature) (A B : Axis) := List (Tree S A × Tree S B)

def marks (d : Nat) (x : Tree S A) := (S.paths d).map x.walk

def visible (d : Nat) (T : Roots S A B) : Roots S A B :=
  T.flatMap fun t => (S.paths d).map fun p => (t.1.walk p,t.2.walk p)

def labels (T : Roots S A B) : Pairs A B :=
  T.flatMap fun t => (List.range S.bound).map fun i => (t.1.field i,t.2.field i)

variable {T : Roots S A B} {x : Tree S A} {y : Tree S B}

theorem self_marked (d : Nat) (x : Tree S A) : x ∈ marks d x :=
  List.mem_map.mpr ⟨[],S.nil_path d,rfl⟩

theorem root_visible (d : Nat) (m : (x,y) ∈ T) : (x,y) ∈ visible d T :=
  List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨[],S.nil_path d,rfl⟩⟩

theorem visible_mono (le : d ≤ k) {u} (m : u ∈ visible d T) : u ∈ visible k T := by
  obtain ⟨t,mt,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp hit
  exact List.mem_flatMap.mpr ⟨_,mt,List.mem_map.mpr ⟨_,S.paths_mono le mp,rfl⟩⟩

theorem child_visible (m : (x,y) ∈ visible d T) {i : Nat} (hi : i < S.bound) :
    (x.child i,y.child i) ∈ visible (d+1) T := by
  obtain ⟨t,mt,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨p,mp,eq⟩ := List.mem_map.mp hit
  cases eq
  exact List.mem_flatMap.mpr ⟨_,mt,List.mem_map.mpr ⟨_,Signature.path_step mp hi,rfl⟩⟩

theorem field_label (m : (x,y) ∈ T) {i : Nat} (hi : i < S.bound) :
    (x.field i,y.field i) ∈ labels T :=
  List.mem_flatMap.mpr ⟨_,m,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩⟩

theorem labels_mono (le : d ≤ k) {u} (m : u ∈ labels (visible d T)) :
    u ∈ labels (visible k T) := by
  obtain ⟨_,mt,hit⟩ := List.mem_flatMap.mp m
  exact List.mem_flatMap.mpr ⟨_,visible_mono le mt,hit⟩

theorem visible_swap (T : Roots S A B) (d : Nat) :
    visible d (T.map Prod.swap) = (visible d T).map Prod.swap := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    unfold visible at *
    simp only [List.map_cons,List.flatMap_cons,List.map_append,List.map_map,ih]
    rfl

theorem labels_swap (T : Roots S A B) :
    labels (T.map Prod.swap) = (labels T).map Prod.swap := by
  induction T with
  | nil => rfl
  | cons t T ih =>
    unfold labels at *
    simp only [List.map_cons,List.flatMap_cons,List.map_append,List.map_map,ih]
    rfl

end InvarGenT.Rational
