import JCA.Certificate.Generators.Reconstruction

namespace JCA.Certificate.Generators
open Pattern Classical
variable {S : Type} {rank : S → Nat} {n : Nat}

theorem length_bound {α β : Type} (xs : List α) (f : α → List β) (k : Nat)
    (h : ∀ x, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have := h x
    omega

def children : Term rank n → List (Term rank n)
  | .hole _ => []
  | .node _ args => List.ofFn args

variable (z : Zero rank) (μ : Bodies rank n) (M : List (Term rank n)) (B : Bodies rank n)

/-- Every omitted subtree is either a strategy root or a direct child
    of an inspected constructor. Counting even unused entries is cheap. -/
def sites := M.flatMap children ++ List.ofFn B

theorem site_count {r : Nat} (arity : ∀ g, rank g ≤ r) :
    (sites M B).length ≤ M.length * r + n := by
  rw [sites,List.length_append,List.length_ofFn]
  apply Nat.add_le_add_right
  apply length_bound
  intro t
  cases t with
  | hole => exact Nat.zero_le _
  | node g args => simpa [children] using arity g

/-- A copy of the closed table for the permissions at this site.
    Each value has one canonical reconstruction under those permissions. -/
noncomputable def localTable (t : Term rank n) :=
  let marks := M.map (sub μ)
  (pool z marks).map (decode z (inputs z marks μ) (fun x => occurs x t))

theorem local_closed (t : Term rank n) : Closed (localTable z μ M t) :=
  closed_decode _ _ _ (closed_pool _ _)

theorem fill_mem (t : Term rank n) : fill z (M.map (sub μ)) μ t ∈ localTable z μ M t :=
  List.mem_map.mpr ⟨_,in_pool _ _ _,rfl⟩

@[simp] theorem local_length (t : Term rank n) :
    (localTable z μ M t).length = M.length + n + 1 := by simp [localTable]

noncomputable def graph : List (Term rank n) :=
  M.map (change z μ M) ++ holes rank n ++ (sites M B).flatMap (localTable z μ M)

theorem at_site {t : Term rank n} (h : t ∈ sites M B) : change z μ M t ∈ graph z μ M B := by
  simp only [graph,List.mem_append]
  cases t with
  | hole x => exact .inl (.inr (hole_mem x))
  | node g args =>
    by_cases ht : node g args ∈ M
    · exact .inl (.inl (List.mem_map.mpr ⟨_,ht,rfl⟩))
    · rw [change,if_neg ht]
      exact .inr (List.mem_flatMap.mpr ⟨_,h,fill_mem _ _ _ _⟩)

theorem graph_closed : Closed (graph z μ M B) := by
  intro g args mem i
  simp only [graph,List.mem_append,List.mem_map,holes,List.mem_ofFn,List.mem_flatMap] at mem
  rcases mem with ((⟨t,h,eq⟩|⟨x,eq⟩)|⟨t,h,loc⟩)
  · cases t with
    | hole => contradiction
    | node f cs =>
      rw [change_node z μ M h] at eq
      cases eq
      exact at_site _ _ _ _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨_,h,List.mem_ofFn.mpr ⟨i,rfl⟩⟩))
  · cases eq
  · exact List.mem_append_right _
      (List.mem_flatMap.mpr ⟨_,h,local_closed z μ M _ loc i⟩)

theorem graph_roots (i : Fin n) : change z μ M (B i) ∈ graph z μ M B :=
  at_site z μ M B (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i,rfl⟩))

theorem graph_bound {r : Nat} (arity : ∀ g, rank g ≤ r) :
    (graph z μ M B).length ≤ rebuildBound n M.length r := by
  rw [graph,List.length_append,List.length_append,List.length_map,holes_length,rebuildBound]
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (site_count M B arity))
  exact length_bound _ _ _ (fun t => Nat.le_of_eq (local_length _ _ _ t))

end JCA.Certificate.Generators
