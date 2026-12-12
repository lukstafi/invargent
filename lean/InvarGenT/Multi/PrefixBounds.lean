import InvarGenT.Multi.Prefixes
import InvarGenT.Multi.JoinDepth
import InvarGenT.Multi.Sharing

/- Tree size and sharing are measured on actual syntax. The lower bounds
   range over all solutions, allowing both operations and arbitrary depth. -/
namespace InvarGenT.Lattice.Multi.Prefixes
open Chain Task

variable {n : Nat} {r : Reading} {t : Terms plain}

def off : Point plain := ⟨plain.empty,fun _ => false⟩

theorem off_misses (ok : (task n).Solution r t) {i : Nat} (le : i ≤ n) :
    ¬off.val (t (out i)) := by
  rw [forced ok off le,truth]
  simp [off]

theorem row_hits (ok : (task n).Solution r t) (j : Nat) {i : Nat} (le : i ≤ n) :
    (row j).val (t (out i)) ↔ j < i := by
  rw [forced ok _ le,truth]
  simp [row,key]
  exact ⟨fun ⟨_,_,_⟩ => by omega,fun h => ⟨j,h,rfl⟩⟩

theorem must_read (ok : (task n).Solution r t) {i : Nat} (le : i ≤ n) :
    ∀ x ∈ keys i, x ∈ (t (out i)).reads := by
  intro _ m
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
  apply Classical.byContradiction
  intro missing
  have same : Point.Same (t (out i)).reads (row j) off := by
    refine ⟨rfl,fun y hit => ?_⟩
    have ne : y ≠ key j := fun eq => missing (eq ▸ hit)
    simp [row,off,ne]
  have yes := (row_hits ok j le).mpr (List.mem_range.mp hj)
  rw [same.agree _ (fun _ a => a)] at yes
  exact off_misses ok le yes

private theorem probes (i : Nat) (x : Name) :
    Probes.hits ((List.range i).map row) (.name x) ≤ 1 := by
  unfold Probes.hits
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.countP_append]
    by_cases h : x = key i
    · have prior : ((List.range i).map row).countP (fun v => v.val (.name x)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro _ m
        obtain ⟨j,mj,rfl⟩ := List.mem_map.mp m
        have lt := List.mem_range.mp mj
        change ¬ decide (x = key j) = true
        rw [decide_eq_true_eq,h]
        intro eq
        change 2*i+1 = 2*j+1 at eq
        omega
      rw [prior]
      simp [Point.val,Tree.eval,row,h]
    · simpa [List.countP_cons,Point.val,Tree.eval,row,h] using ih

/-- No fixed limit on nested joins suffices on this pure fragment. -/
theorem depth (ok : (task n).Solution r t) {i : Nat} (le : i ≤ n) :
    i ≤ 2 ^ joinDepth (t (out i)) := by
  have count : Probes.hits ((List.range i).map row) (t (out i)) = i := by
    have all : Probes.hits ((List.range i).map row) (t (out i)) =
        ((List.range i).map row).length := by
      apply List.countP_eq_length.mpr
      intro _ m
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp m
      exact (row_hits ok j le).mpr (List.mem_range.mp hj)
    simpa using all
  have bound := Probes.bound off ((List.range i).map row) (fun g => Fin.elim0 g)
    (fun x _ => probes i x) _ (off_misses ok le)
  rwa [count] at bound

theorem distinct (ok : (task n).Solution r t) :
    ((List.range (n+1)).map (fun i => t (out i))).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j mi mj lt eq
  have hit := (row_hits ok i (Nat.le_of_lt_succ (List.mem_range.mp mj))).mpr lt
  rw [← eq,row_hits ok i (Nat.le_of_lt_succ (List.mem_range.mp mi))] at hit
  exact Nat.lt_irrefl _ hit

theorem pool_size (ok : (task n).Solution r t) {pool : List (Tree plain)}
    (all : ∀ x ∈ (task n).hidden, t x ∈ pool) : n+1 ≤ pool.length := by
  have bound := nodup_size (distinct ok) (ys := pool) (by
    intro _ m
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
    exact all _ (hid (Nat.le_of_lt_succ (List.mem_range.mp h))))
  simpa using bound

private theorem leaves (s : Tree plain) : 2 * s.reads.length ≤ treeNodes s + 1 := by
  induction s <;> simp [treeNodes,Tree.reads] <;> omega

theorem per_output (ok : (task n).Solution r t) {i : Nat} (le : i ≤ n) :
    2*i ≤ treeNodes (t (out i)) + 1 := by
  have uniqueKeys : (keys i).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {a b} h eq => h (by unfold key at eq; omega))
      List.nodup_range)
  have count := nodup_size uniqueKeys (must_read ok le)
  simp only [keys,List.length_map,List.length_range] at count
  exact Nat.le_trans (Nat.mul_le_mul_left 2 count) (leaves _)

def total (t : Terms plain) : Nat → Nat
  | 0 => treeNodes (t (out 0))
  | i+1 => total t i + treeNodes (t (out (i+1)))

private theorem term_size (i : Nat) : treeNodes (term (i+1)) = 2*i+1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [term]
    simp only [treeNodes,ih]
    omega

theorem unshared (ok : (task n).Solution r t) :
    n*n+1 ≤ total t n ∧ total (tuple n) n = n*n+1 := by
  suffices ∀ i ≤ n, i*i+1 ≤ total t i ∧ total (tuple n) i = i*i+1 from
    this n (Nat.le_refl _)
  intro i le
  induction i with
  | zero =>
    rw [total,total,at_out (Nat.zero_le n)]
    exact ⟨by cases t (out 0) <;> simp [treeNodes],rfl⟩
  | succ i ih =>
    obtain ⟨lower,exactSize⟩ := ih (by omega)
    have m := per_output ok le
    rw [total,total,at_out le,term_size,Nat.succ_mul,Nat.mul_succ]
    omega

/-- Count only nodes reachable from the requested outputs. -/
def Packed (n : Nat) (pool : List (Tree plain)) (t : Terms plain) :=
  ∀ i ≤ n, ∀ u ∈ nodes (t (out i)), u ∈ pool

private theorem root (s : Tree plain) : s ∈ nodes s := by
  cases s <;> exact .head _

private theorem leaf (s : Tree plain) (x : Name) (hit : x ∈ s.reads) :
    Tree.name x ∈ nodes s := by
  induction s with
  | name y =>
    cases List.mem_singleton.mp hit
    exact .head _
  | join l u ih jh | meet l u ih jh =>
    rw [nodes]
    exact List.mem_cons_of_mem _ (List.mem_append.mpr ((List.mem_append.mp hit).imp ih jh))
  | _ => contradiction

private theorem other_leaves (n : Nat) :
    ((List.range n).map (fun j => Tree.name (p:=plain) (key (j+1)))).Nodup := by
  apply List.pairwise_map.mpr
  refine List.Pairwise.imp ?_ List.nodup_range
  intro i j ne eq
  apply ne
  simp [key] at eq
  omega

/-- Count n+1 different roots, and n−1 more leaves for all the keys
    except the first. The latter leaves cannot coincide with a root. -/
theorem shared_min (ok : (task (n+1)).Solution r t) {pool : List (Tree plain)}
    (all : Packed (n+1) pool t) : 2*(n+1) ≤ pool.length := by
  let roots := (List.range (n+2)).map (fun i => t (out i))
  let rest := (List.range n).map (fun j => Tree.name (p:=plain) (key (j+1)))
  have no : (roots ++ rest).Nodup := by
    refine List.pairwise_append.mpr ⟨distinct ok,other_leaves n,?_⟩
    intro _ mi _ mj eq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mj
    have le := Nat.le_of_lt_succ (List.mem_range.mp hi)
    cases i with
    | zero =>
      apply Nat.not_lt_zero (j+1)
      apply (row_hits ok (j+1) le).mp
      rw [eq]
      exact decide_eq_true rfl
    | succ i =>
      have h := (row_hits ok 0 le).mpr (Nat.zero_lt_succ _)
      rw [eq] at h
      change decide (key (j+1) = key 0) = true at h
      simp [key] at h
      omega
  have size := nodup_size no (ys:=pool) (by
    intro x m
    rcases List.mem_append.mp m with a | b
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp a
      exact all i (Nat.le_of_lt_succ (List.mem_range.mp hi)) _ (root _)
    · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp b
      have le := Nat.le_refl (n+1)
      exact all _ le _ (leaf _ _ (must_read ok le _ ((key_in ..).mpr
        (Nat.succ_lt_succ (List.mem_range.mp hj))))))
  simp only [roots,rest,List.length_append,List.length_map,List.length_range] at size
  omega

private theorem nested {i n : Nat} (le : i ≤ n) (u : Tree plain) (m : u ∈ nodes (term i)) :
    u = .bot ∨ u ∈ nodes (term n) := by
  induction le with
  | refl => exact .inr m
  | @step k _ ih =>
    rcases ih with bot | prev
    · exact .inl bot
    cases k with
    | zero => exact .inl (List.mem_singleton.mp prev)
    | succ k =>
      rw [term,nodes]
      exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ prev))

theorem shared_attained (n : Nat) :
    ∃ pool : List (Tree plain), pool.length = 2*(n+1) ∧
      Contains pool (tuple (n+1)) := by
  refine ⟨.bot :: nodes (term (n+1)),?_,?_⟩
  · rw [List.length_cons,node_count,term_size]
    omega
  · intro x u m
    exact List.mem_cons.mpr (nested (Nat.min_le_right _ _) u m)

end InvarGenT.Lattice.Multi.Prefixes
