import InvarGenT.Symbolic.Language

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

def used (xs : List Name) (p : Form L) := xs.filter (p.free.contains ·)

@[simp] theorem mem_used {x : Name} {xs : List Name} {p : Form L} :
    x ∈ used xs p ↔ x ∈ xs ∧ x ∈ p.free := by simp [used]

def Apart (xs : List Name) (p q : Form L) := ∀ x ∈ used xs p, x ∉ q.free

theorem Apart.flip {xs : List Name} {p q : Form L} (h : Apart xs p q) : Apart xs q p := by
  intro x m n
  have b := mem_used.mp m
  exact h x (mem_used.mpr ⟨b.1,n⟩) b.2

def meets (xs : List Name) (p q : Form L) := (used xs p).any (q.free.contains ·)

@[simp] theorem no_meet {xs : List Name} {p q : Form L} :
    meets xs p q = false ↔ Apart xs p q := by simp [meets,Apart,List.any_eq_false]

theorem distinct_groups {xs : List Name} {gs : List (Form L)} (h : gs.Pairwise (Apart xs))
    {p q : Form L} (mp : p ∈ gs) (mq : q ∈ gs) (ne : p ≠ q) : Apart xs p q := by
  induction gs with
  | nil => cases mp
  | cons g gs ih =>
    obtain ⟨first,tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp mp with rfl | m
    · rcases List.mem_cons.mp mq with eq | n
      · exact (ne eq.symm).elim
      · exact first q n
    · rcases List.mem_cons.mp mq with rfl | n
      · exact (first p m).flip
      · exact ih tail m n

/-- A new conjunct can join previously disjoint groups. Merge *all*
    groups it touches before continuing, as in Checker.miniscope. -/
def addGroup (xs : List Name) (gs : List (Form L)) (p : Form L) : List (Form L) :=
  let (joined,apart) := gs.partition (meets xs p)
  apart ++ [conj (p :: joined)]

theorem separate_add {xs : List Name} {gs : List (Form L)}
    (h : gs.Pairwise (Apart xs)) (p : Form L) : (addGroup xs gs p).Pairwise (Apart xs) := by
  simp only [addGroup,List.partition_eq_filter_filter,List.pairwise_append]
  refine ⟨h.filter _,List.pairwise_singleton ..,?_⟩
  intro a ma b mb
  obtain rfl := List.mem_singleton.mp mb
  obtain ⟨mem,miss⟩ := List.mem_filter.mp ma
  have no : meets xs p a = false := by simpa using miss
  intro x read here
  rw [free_conj] at here
  obtain ⟨q,mq,hx⟩ := List.mem_flatMap.mp here
  rcases List.mem_cons.mp mq with rfl | good
  · exact (no_meet.mp no).flip x read hx
  · obtain ⟨qmem,yes⟩ := List.mem_filter.mp good
    have ne : a ≠ q := by rintro rfl; rw [no] at yes; contradiction
    exact distinct_groups h mem qmem ne x read hx

theorem add_iff (w : L.World) (ρ : Values L) (xs : List Name) (gs : List (Form L))
    (p : Form L) : Holds w ρ (conj (addGroup xs gs p)) ↔
      Holds w ρ (conj gs) ∧ Holds w ρ p := by
  let test := meets xs p
  let joined := (gs.partition test).1
  let apart := (gs.partition test).2
  have mem (q) : q ∈ gs ↔ q ∈ joined ∨ q ∈ apart := List.mem_partition
  change Holds w ρ (conj (apart ++ [conj (p :: joined)])) ↔ _
  simp only [holds_conj,List.forall_mem_append,List.forall_mem_singleton,List.forall_mem_cons]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨fun q mq => Or.elim ((mem q).mp mq) (c q) (a q),b⟩
  · rintro ⟨all,h⟩
    exact ⟨fun q m => all q ((mem _).mpr (.inr m)),h,
      fun q m => all q ((mem _).mpr (.inl m))⟩

theorem grouped (xs : List Name) (fs : List (Form L)) (w : L.World) (ρ : Values L) :
    let gs := fs.foldl (addGroup xs) []
    gs.Pairwise (Apart xs) ∧ (Holds w ρ (conj gs) ↔ Holds w ρ (conj fs)) := by
  suffices aux : ∀ gs : List (Form L), gs.Pairwise (Apart xs) →
      (fs.foldl (addGroup xs) gs).Pairwise (Apart xs) ∧
        (Holds w ρ (conj (fs.foldl (addGroup xs) gs)) ↔
          Holds w ρ (conj gs) ∧ Holds w ρ (conj fs)) by
    simpa only [conj,holds_top,true_and] using aux [] .nil
  induction fs with
  | nil => intro gs h; simpa [conj]
  | cons p ps ih =>
    intro gs h
    obtain ⟨sep,valid⟩ := ih _ (separate_add h p)
    rw [add_iff,and_assoc] at valid
    exact ⟨sep,valid⟩

end InvarGenT.Symbolic
