import JCA.Designated.Comparable

namespace JCA.Designated.Frontier
open Pattern Certificate Decision Classical

variable {S : Type} {rank : S → Nat} {n : Nat}

namespace Phase

variable (P : Phase rank n)

/-- A generator that stops at the current root is used directly. Every
    other successful construction reaches each frontier member, since
    a generator can only stop at a mark. -/
theorem generate {A : Term rank n → Prop} (inside : ∀ t, A t → t ∈ P.marks)
    (t : Term rank n) (made : Made A t) :
    Made (fun v => ∃ s, A s ∧ P.first s = v) (P.first t) := by
  by_cases root : A t
  · exact .leaf ⟨_,root,rfl⟩
  cases t with
  | hole => cases made with | leaf h => exact (root h).elim
  | node g args =>
    by_cases hit : node g args ∈ P.fixed
    · rw [P.first_keep hit]
      cases made with
      | leaf h => exact (root h).elim
      | node children => exact .node fun i => generate inside _ (children i)
    · rw [P.first_expand hit]
      apply (expand_made ..).compose
      rintro _ ⟨v,h,rfl⟩
      exact generate inside h.choose (h.choose_spec.1.preserve inside made root)
termination_by height t
decreasing_by
  all_goals subst_vars
  · exact shorter args _
  · exact h.choose_spec.1.bound.1

noncomputable def table (p : Term rank n) :=
  (Generators.pool P.z P.later).map (expand P.z (P.ref p) (P.read p))

noncomputable def graph := P.marks.map P.first ++ P.marks.flatMap P.table

theorem graph_length :
    P.graph.length = P.marks.length + P.marks.length * (P.later.length + n + 1) := by
  rw [graph,List.length_append,List.length_map]
  have len (ts : List (Term rank n)) :
      (ts.flatMap P.table).length = ts.length * (P.later.length + n + 1) := by
    induction ts with
    | nil => simp
    | cons p ps ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
      simp [table,Nat.add_comm]
  rw [len]

theorem root {t} (m : t ∈ P.marks) : P.first t ∈ P.graph :=
  List.mem_append_left _ (List.mem_map.mpr ⟨_,m,rfl⟩)

theorem table_in {t} (m : t ∈ P.marks) {p} (h : p ∈ P.table t) : p ∈ P.graph :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,m,h⟩)

theorem table_children {t} (m : t ∈ P.marks) {g : S} {args : Fin (rank g) → Term rank n}
    (hit : node g args ∈ P.table t)
    (ih : ∀ u, Below P.marks t u → P.first u = node g args → ∀ i, args i ∈ P.graph)
    (i) : args i ∈ P.graph := by
  have all := expand_closed P.z (P.ref t) (P.read t)
    (Generators.closed_pool P.z P.later)
    (G := P.graph) (fun p h => P.table_in m (List.mem_map.mpr ⟨_,h,rfl⟩))
    (fun _ h => P.root h.choose_spec.1.bound.2) hit i
  rcases all with inGraph | ⟨_,v,h,eq⟩
  · exact inGraph
  · exact ih _ h.choose_spec.1 eq i

theorem children_in (t) (m : t ∈ P.marks) {g : S} {args : Fin (rank g) → Term rank n}
    (eq : P.first t = node g args) (i) : args i ∈ P.graph := by
  cases t with
  | hole => rw [first_hole] at eq; contradiction
  | node f xs =>
    by_cases hit : node f xs ∈ P.fixed
    · rw [P.first_keep hit] at eq
      cases eq
      exact P.root (P.children hit _)
    · apply P.table_children m _ _ i
      · rw [P.first_expand hit] at eq
        exact List.mem_map.mpr ⟨_,Generators.in_pool _ _ _,eq⟩
      · intro u below e j
        exact children_in u below.bound.2 e j
termination_by height t
decreasing_by subst_vars; exact below.bound.1

theorem graph_closed : Certificate.Closed P.graph := by
  intro g args m i
  rcases List.mem_append.mp m with f | h
  · obtain ⟨t,hit,eq⟩ := List.mem_map.mp f
    exact P.children_in _ hit eq i
  · obtain ⟨t,hit,mem⟩ := List.mem_flatMap.mp h
    exact P.table_children hit mem (fun u below => P.children_in u below.bound.2) i

end Phase

theorem made_decode {A : Fin n → Prop} {ν : Bodies rank n} {p : Term rank n}
    (z : Zero rank) (made : Made (fun t => ∃ i, A i ∧ ν i = t) p) :
    (Generators.decode z ν A p).sub ν = p := by
  induction made with
  | leaf h => exact Generators.generator _ _ _ h
  | node _ ih => exact Generators.build _ _ _ ih

theorem made_sub (σ : Bodies rank n) (p : Term rank n) {A : Fin n → Prop}
    (allowed : ∀ i, occurs i p → A i) :
    Made (fun t => ∃ i, A i ∧ σ i = t) (p.sub σ) := by
  induction p with
  | hole i => exact .leaf ⟨i,allowed i rfl,rfl⟩
  | node _ _ ih => exact .node fun j => ih j (fun i h => allowed i ⟨j,h⟩)

end JCA.Designated.Frontier
