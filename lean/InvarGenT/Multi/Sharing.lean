import InvarGenT.Multi.Direct

/- Bound the number of distinct subterms in the direct construction.
   A substitution can refer to the old layer without copying it. -/
namespace InvarGenT.Lattice.Multi.Task
variable {p : Order}

def nodes : Tree p → List (Tree p)
  | .meet l r => .meet l r :: (nodes l ++ nodes r)
  | .join l r => .join l r :: (nodes l ++ nodes r)
  | t => [t]

theorem node_count (s : Tree p) : (nodes s).length = treeNodes s := by
  induction s <;> simp_all [nodes,treeNodes]

def Contains (pool : List (Tree p)) (t : Terms p) :=
  ∀ x u, u ∈ nodes (t x) → u ∈ pool

theorem subst_node (D : Task p) (t : Terms p) (s u : Tree p)
    (m : u ∈ nodes (D.subst t s)) :
    (∃ x, u ∈ nodes (t x)) ∨ ∃ w ∈ nodes s, D.subst t w = u := by
  induction s with
  | name x =>
    by_cases h : x ∈ D.hidden
    · rw [subst,if_pos h] at m
      exact .inl ⟨x,m⟩
    · rw [subst,if_neg h] at m
      exact .inr ⟨_,m,by cases List.mem_singleton.mp m; simp [subst,h]⟩
  | meet l r ih jh | join l r ih jh =>
    rw [subst,nodes] at m
    rcases List.mem_cons.mp m with rfl | more
    · exact .inr ⟨_,.head _,rfl⟩
    rcases List.mem_append.mp more with left | right
    · exact (ih left).imp_right fun ⟨w,mw,eq⟩ =>
        ⟨w,List.mem_cons_of_mem _ (List.mem_append_left _ mw),eq⟩
    · exact (jh right).imp_right fun ⟨w,mw,eq⟩ =>
        ⟨w,List.mem_cons_of_mem _ (List.mem_append_right _ mw),eq⟩
  | _ => exact .inr ⟨_,m,by cases List.mem_singleton.mp m; rfl⟩

def spine (b : Bool) : List (Tree p) → List (Tree p)
  | [] | [_] => []
  | x::y::ys => Normal.chain b (x::y::ys) :: spine b (y::ys)

theorem spine_size (b : Bool) (x : Tree p) (xs : List (Tree p)) :
    (spine b (x::xs)).length = xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih => rw [spine,List.length_cons,ih,List.length_cons]

theorem spine_node (b : Bool) (x : Tree p) (xs : List (Tree p)) {u : Tree p}
    (m : u ∈ nodes (Normal.chain b (x::xs))) :
    u ∈ spine b (x::xs) ∨ ∃ w ∈ x::xs, u ∈ nodes w := by
  induction xs generalizing x with
  | nil => exact .inr ⟨_,.head _,m⟩
  | cons y ys ih =>
    have eq : nodes (Normal.chain b (x::y::ys)) =
        Normal.chain b (x::y::ys) :: (nodes x ++ nodes (Normal.chain b (y::ys))) := by
      cases b <;> rfl
    rw [eq] at m
    rw [spine]
    rcases List.mem_cons.mp m with first | rest
    · exact .inl (List.mem_cons.mpr (.inl first))
    rcases List.mem_append.mp rest with left | right
    · exact .inr ⟨_,.head _,left⟩
    rcases ih y right with middle | ⟨w,mw,hit⟩
    · exact .inl (List.mem_cons_of_mem _ middle)
    · exact .inr ⟨w,List.mem_cons_of_mem _ mw,hit⟩

variable (D : Task p)

def outer (d : Direction) (t : Terms p) (x : Name) :=
  spine (!d.bit) ((D.sources d x).map (D.subst t))

def layer (d : Direction) (t : Terms p) :=
  ((unique D.hidden).flatMap (D.outer d t)) ++
    ((D.goals.flatMap fun e => nodes (d.body e)).map (D.subst t))

theorem advance_covered (d : Direction) {pool : List (Tree p)} {t : Terms p}
    (base : extreme p d 0 ∈ pool) (h : Contains pool t) : Contains (pool ++ D.layer d t) (D.advance d t) := by
  intro x u m
  by_cases no : D.sources d x = []
  · rw [advance,no,List.map_nil,Normal.chain] at m
    apply List.mem_append_left
    cases d <;> cases List.mem_singleton.mp m <;> exact base
  obtain ⟨y,ys,eq⟩ : ∃ y ys, (D.sources d x).map (D.subst t) = y :: ys := by
    cases eq : (D.sources d x).map (D.subst t) with
    | nil => exact (no (List.map_eq_nil_iff.mp eq)).elim
    | cons => exact ⟨_,_,rfl⟩
  rw [advance,eq] at m
  rcases spine_node _ _ _ m with new | ⟨w,mw,hit⟩
  · have hx : x ∈ D.hidden := by
      by_cases m : x ∈ D.hidden
      · exact m
      · exact (no (by simp [sources,m])).elim
    have outerHit : u ∈ D.outer d t x := by
      rw [outer,eq]
      exact new
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨x,(mem_unique ..).mpr hx,outerHit⟩))
  rw [← eq] at mw
  obtain ⟨s,src,rfl⟩ := List.mem_map.mp mw
  obtain ⟨_,e,me,_,rfl⟩ := (D.sources_iff ..).mp src
  rcases D.subst_node _ _ _ hit with ⟨y,my⟩ | ⟨w,mw,eq⟩
  · exact List.mem_append_left _ (h y _ my)
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨w,List.mem_flatMap.mpr ⟨e,me,mw⟩,eq⟩))

end InvarGenT.Lattice.Multi.Task
