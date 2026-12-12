import JCA.Designated.Rebuild

namespace JCA.Designated.Frontier
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
  (z : Zero rank) (M roots : List (Term rank n)) (μ σ : Bodies rank n)

noncomputable def table (t : Term rank n) :=
  (phase z M roots μ σ).graph.map
    (Generators.decode z (newInput z M roots μ σ) (fun i => occurs i t))

noncomputable def graph :=
  M.map (change z M roots μ σ) ++ Generators.holes rank n ++
    (sites M roots).flatMap (table z M roots μ σ)

theorem at_site {t} (hit : t ∈ sites M roots) :
    change z M roots μ σ t ∈ graph z M roots μ σ := by
  cases t with
  | hole x => exact List.mem_append_left _ (List.mem_append_right _ (Generators.hole_mem x))
  | node g args =>
    by_cases m : node g args ∈ M
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩))
    · rw [change,if_neg m]
      have mark : (node g args).sub μ ∈ (phase z M roots μ σ).marks :=
        List.mem_append_right _ (List.mem_map.mpr ⟨_,hit,rfl⟩)
      exact List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨_,hit,List.mem_map.mpr ⟨_,Phase.root _ mark,rfl⟩⟩)

theorem graph_closed : Certificate.Closed (graph z M roots μ σ) := by
  intro g args mem i
  rcases List.mem_append.mp mem with left | right
  · rcases List.mem_append.mp left with kept | var
    · obtain ⟨t,m,eq⟩ := List.mem_map.mp kept
      cases t with
      | hole => contradiction
      | node f xs =>
        rw [change_node _ _ _ _ _ m] at eq
        cases eq
        exact at_site _ _ _ _ _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨_,m,List.mem_ofFn.mpr ⟨_,rfl⟩⟩))
    · obtain ⟨x,h⟩ := List.mem_ofFn.mp var
      cases h
  · obtain ⟨t,ht,loc⟩ := List.mem_flatMap.mp right
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,ht,
      Generators.closed_decode _ _ _ (Phase.graph_closed _) loc i⟩)

def siteCount (r m a : Nat) := m*r + a

def phaseBound (n r m a : Nat) :=
  let marks := n+n + siteCount r m a
  marks + marks*(m+n+1)

def graphBound (n r m a : Nat) := m+n + siteCount r m a * phaseBound n r m a

theorem graph_bound {r m a : Nat} (arity : ∀ g, rank g ≤ r)
    (marked : M.length ≤ m) (rootCount : roots.length ≤ a) :
    (graph z M roots μ σ).length ≤ graphBound n r m a := by
  have count : (sites M roots).length ≤ siteCount r m a := by
    rw [sites,List.length_append]
    apply Nat.add_le_add _ rootCount
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ marked)
    apply Generators.length_bound
    intro t
    cases t with
    | hole => exact Nat.zero_le _
    | node g args => simpa [Generators.children] using arity g
  let P := phase z M roots μ σ
  have marks : P.marks.length ≤ n+n + siteCount r m a := by
    simp only [P,phase,List.length_append,Generators.holes_length,List.length_ofFn,List.length_map]
    exact Nat.add_le_add_left count _
  have later : P.later.length ≤ m := by
    simp only [P,phase,List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) marked
  rw [graph,List.length_append,List.length_append,List.length_map,Generators.holes_length]
  apply Nat.add_le_add (Nat.add_le_add_right marked _)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ count)
  apply Generators.length_bound
  intro t
  rw [table,List.length_map,Phase.graph_length]
  exact Nat.add_le_add marks (Nat.mul_le_mul marks (Nat.add_le_add_right
    (Nat.add_le_add_right later _) _))

theorem compressed {r m a : Nat} (arity : ∀ g, rank g ≤ r)
    (marked : M.length ≤ m) (rootCount : roots.length ≤ a) :
    ∃ ts, Certificate.Closed ts ∧
      (∀ t ∈ roots, change z M roots μ σ t ∈ ts) ∧ ts.length ≤ graphBound n r m a :=
  ⟨_,graph_closed z M roots μ σ,fun _ h => at_site _ _ _ _ _ (List.mem_append_right _ h),
    graph_bound _ _ _ _ _ arity marked rootCount⟩

end JCA.Designated.Frontier
