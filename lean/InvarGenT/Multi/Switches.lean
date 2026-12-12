import InvarGenT.Multi.SparseCost
import InvarGenT.Multi.Chain
import InvarGenT.Multi.Solve

/- A connected path with one independent visible switch at each
   comparison. The full product has exponentially many rows. -/
namespace InvarGenT.Lattice.Multi.Switches
open Chain

def gate (i : Nat) : Edge plain :=
  ⟨.meet (.name (key i)) (.name (out i)),
   .meet (.name (key i)) (.name (out (i+1)))⟩

def network (n : Nat) : Task plain :=
  ⟨[], ⟨.top,.name (out 0)⟩ :: ⟨.name (out n),.bot⟩ :: (List.range n).map gate,
    (List.range (n+1)).map out, fun _ => []⟩

theorem hidden {n i : Nat} (h : i ≤ n) : out i ∈ (network n).hidden :=
  List.mem_map.mpr ⟨i,List.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩

theorem switch (n i : Nat) : key i ∉ (network n).hidden := input (n+1) i

theorem inputs (n x : Nat) :
    x ∈ (network n).inputs ↔ x ∈ (List.range n).map key := by
  rw [Task.inputs,mem_unique]
  change x ∈ [] ++ _ ↔ _
  rw [List.nil_append,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨hit,free⟩
    obtain ⟨e,m,mx⟩ := List.mem_flatMap.mp hit
    rcases List.mem_cons.mp m with rfl | rest
    · simp [Tree.reads] at mx
      exact (free (mx ▸ hidden (Nat.zero_le _))).elim
    rcases List.mem_cons.mp rest with rfl | more
    · simp [Tree.reads] at mx
      exact (free (mx ▸ hidden (Nat.le_refl _))).elim
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp more
    have lt := List.mem_range.mp mi
    simp [gate,Tree.reads] at mx
    rcases mx with eq | eq | eq | eq
    · exact List.mem_map.mpr ⟨_,mi,eq.symm⟩
    · exact (free (eq ▸ hidden (Nat.le_of_lt lt))).elim
    · exact List.mem_map.mpr ⟨_,mi,eq.symm⟩
    · exact (free (eq ▸ hidden lt)).elim
  · intro m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    exact ⟨List.mem_flatMap.mpr ⟨gate i,.tail _ (.tail _ (List.mem_map.mpr ⟨_,mi,rfl⟩)),
      .head _⟩,switch n i⟩

theorem global (n : Nat) : (network n).rows.length = 2^n := by
  have no : ((List.range n).map key).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp (fun {i j} ne eq => ne (by unfold key at eq; omega))
      List.nodup_range
  have same : (network n).inputs.length = ((List.range n).map key).length :=
    Nat.le_antisymm (nodup_size (nodup_unique _) fun _ => (inputs ..).mp)
      (nodup_size no fun _ => (inputs ..).mpr)
  have all (vs : List (Point plain)) : (vs.filter (fun v => v.check (network n).pre)) = vs :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  rw [Task.rows,all,sample_count,same,List.length_map,List.length_range]
  exact Nat.one_mul _

theorem small (n : Nat) : (network n).LocalWidth 1 := by
  have empty (x : Name) : (network n).visible x = [] := rfl
  have nil : (network n).context [] = [] := rfl
  constructor
  · intro x _
    rw [empty,nil]; decide
  · intro e m
    rcases List.mem_cons.mp m with rfl | tail
    · simp only [Task.relevant,Task.depends,if_pos (hidden (Nat.zero_le _)),empty,
        List.nil_append,nil,List.length_nil,Nat.zero_le]
    rcases List.mem_cons.mp tail with rfl | more
    · simp only [Task.relevant,Task.depends,if_pos (hidden (Nat.le_refl _)),empty,
        List.nil_append,nil,List.length_nil,Nat.zero_le]
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp more
    have lt := List.mem_range.mp mi
    have last : out (i+1) ∈ (network n).hidden := hidden lt
    simp only [gate,Task.relevant,Task.depends,if_neg (switch n i),
      if_pos (hidden (Nat.le_of_lt lt)),if_pos last,empty,List.append_nil]
    change (unique [key i,key i]).length ≤ 1
    simp [unique]

theorem low (n : Nat) : (network n).horn .low := by
  rw [Task.horn,List.all_eq_true]
  intro e m
  rcases List.mem_cons.mp m with rfl | tail
  · simp [Task.width,hidden (Nat.zero_le n)]
  rcases List.mem_cons.mp tail with rfl | more
  · rfl
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp more
  have h : out (i+1) ∈ (network n).hidden := hidden (List.mem_range.mp mi)
  simp [gate,Task.width,switch,h]

theorem high (n : Nat) : (network n).horn .high := by
  rw [Task.horn,List.all_eq_true]
  intro e m
  rcases List.mem_cons.mp m with rfl | tail
  · rfl
  rcases List.mem_cons.mp tail with rfl | more
  · simp [Task.width,hidden (Nat.le_refl n)]
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp more
  have h : out i ∈ (network n).hidden := hidden (Nat.le_of_lt (List.mem_range.mp mi))
  simp [gate,Task.width,switch,h]

theorem routed (n : Nat) (r : Reading) :
    (network (n+1)).solve r 0 = (network (n+1)).projected r .high := by
  let D := network (n+1)
  have m : gate 0 ∈ D.goals := .tail _ (.tail _
    (List.mem_map.mpr ⟨0,List.mem_range.mpr (Nat.zero_lt_succ _),rfl⟩))
  have h₀ : out 0 ∈ D.hidden := hidden (Nat.zero_le _)
  have h₁ : out 1 ∈ D.hidden := hidden (by omega)
  have lower : ¬D.Pure .low := by
    intro pureBounds
    rcases pureBounds _ m with test | ⟨_,_,eq,_⟩
    · exact test _ (.tail _ (.head _)) h₁
    · contradiction
  have upper : ¬D.Pure .high := by
    intro pureBounds
    rcases pureBounds _ m with test | ⟨_,_,eq,_⟩
    · exact test _ (.tail _ (.head _)) h₀
    · contradiction
  have coupled : ¬D.independent := by
    intro single
    obtain ⟨x,_,present⟩ := (D.independent_iff.mp single) _ m
    have alone : D.Alone x (gate 0) := of_decide_eq_true (List.mem_filter.mp present).2
    have first := alone _ (.tail _ (.head _)) h₀
    have second := alone _ (.tail _ (.tail _ (.tail _ (.head _)))) h₁
    exact (by decide : out 0 ≠ out 1) (first.trans second.symm)
  change D.solve r 0 = _
  rw [Task.solve,Task.shortcut,if_neg lower,if_neg upper,if_neg coupled]
  simp [D,high]

theorem linear (n : Nat) : (network n).inputRows ≤ 4*n+6 := by
  have count : (network n).active.length ≤ n+1 := by
    apply Nat.le_trans (unique_length _)
    apply Nat.le_trans (List.length_filter_le ..)
    simp [network]
  have goals : (network n).goals.length = n+2 := by simp [network]
  have le := (network n).input_bound (small n)
  rw [goals,show plain.worlds.length = 1 by rfl] at le
  omega

theorem impossible (n : Nat) (r : Reading) : ¬ (network n).Solvable r := by
  rintro ⟨t,_,ok⟩
  let v : Point plain := ⟨plain.empty,fun _ => true⟩
  let w := (network n).fill v t
  have good : w.satisfies (network n).goals :=
    ((network n).local_iff r.live_nil _).mpr ok v (by simp [network,Point.satisfies,Satisfies])
  have read (i : Nat) : w.env (key i) = true := if_neg (switch n i)
  have reaches (i : Nat) (le : i ≤ n) : w.env (out i) := by
    induction i with
    | zero => exact good _ (.head _) rfl
    | succ i ih =>
      have edge := good (gate i) (.tail _ (.tail _
        (List.mem_map.mpr ⟨i,List.mem_range.mpr le,rfl⟩)))
      exact (Bool.and_eq_true_iff.mp (edge (Bool.and_eq_true_iff.mpr
        ⟨read _,ih (by omega)⟩))).2
  exact Bool.false_ne_true (good _ (.tail _ (.head _)) (reaches n (Nat.le_refl n)))

end InvarGenT.Lattice.Multi.Switches
