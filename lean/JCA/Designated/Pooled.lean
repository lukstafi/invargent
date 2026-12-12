import JCA.Designated.Symbols

namespace JCA.Designated.Family
open Pattern Certificate

variable {S I : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {E : System rank n} {D C : I → System rank n} {rows : List I}
    (all : ∀ i, i ∈ rows) (W : Written (joined D rows) (joined C rows))

def width (n k : Nat) := k*n + (n+n)*n

def limit (n m k : Nat) := (n+n + (n+n) + m) * (width n k + 1)

include all in
/-- Pool the choices for each relevance test with one support path
    per coordinate per side. No new constructors are needed beyond the
    packing symbols. -/
theorem pooled (A : Alphabet rank) (packing : Packing rank)
    (γ : Inputs rank n) (small : E.length ≤ n) (h : Holds E η) (d : ∀ i, Holds (D i) η)
    (rel : ∀ i t, Holds E t → Holds (D i) t → Holds (C i) t) :
    ∃ P : Plan η, (∀ i, γ i ∈ P.marks) ∧ Supports P E ∧
      Small (symbols packing W.nodes) (limit n W.nodes.length rows.length) (project P E) ∧
      Shared D C (Holds (project P E)) := by
  have pre (i : I) : Contains W.nodes (D i) :=
    fun e mem => W.premise _ (List.mem_flatMap.mpr ⟨i,all i,mem⟩)
  have post (i : I) : Contains W.nodes (C i) :=
    fun e mem => W.goal _ (List.mem_flatMap.mpr ⟨i,all i,mem⟩)
  let marks := (List.ofFn η ++ List.ofFn γ) ++ (sides E).map (eval η) ++ W.nodes.map (eval η)
  have input (i) : η i ∈ marks :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have side (t) (m : t ∈ sides E) : t.eval η ∈ marks :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  have written (t) (m : t ∈ W.nodes) : t.eval η ∈ marks :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  have byRow (i : I) : ∃ r : Choices rank, Correct (· ∈ marks) r ∧
      (∀ v, (r v).length ≤ n) ∧ ∀ plans, Keeps plans r →
      ∃ ps, Recorded η plans (E ++ D i) ps ∧ Unifies (C i) (compose ps) := by
    have active : Holds (E ++ D i) η := fun e m => (List.mem_append.mp m).elim (h e) (d i e)
    have roots : Marked (· ∈ marks) η (E ++ D i) := by
      intro e mem
      rcases List.mem_append.mp mem with l | r
      · exact side _ (in_sides l).1
      · exact written _ (pre i _ r).1
    obtain ⟨ps,run,len⟩ := guided_fin active
    obtain ⟨r,corr,size,replay⟩ := collect input roots active run
    exact ⟨r,corr,fun v => Nat.le_trans (size v) len,fun plans k =>
      ⟨ps,replay plans k,(run.mgu.entails A).mp (fun θ a => rel i θ
        (fun e m => a e (List.mem_append_left _ m))
        (fun e m => a e (List.mem_append_right _ m)))⟩⟩
  obtain ⟨r,cr,br,keepRow⟩ := pool rows (fun i => (byRow i).choose)
    (fun i => (byRow i).choose_spec.1) (fun i => (byRow i).choose_spec.2.1)
  obtain ⟨s,cs,bs,keep⟩ := support_requests A (pairs (sides E))
    (fun t m => side _ (pairs_iff.mp m)) input
  let P : Plan η := {
    packing := packing
    marks := marks
    inputs := input
    fixed := fun v => ∃ g args, node g args ∈ W.nodes ∧ (node g args).eval η = v
    children := by
      intro g xs h
      obtain ⟨f,args,m,eq⟩ := h
      cases (Tree.node.inj eq).1
      cases eq_of_heq (Tree.node.inj eq).2
      exact fun i => written _ (W.closed m i)
    choices := fun v => r v ++ s v
    correct := fun v ds m => (List.mem_append.mp m).elim (cr _ _) (cs _ _)
  }
  have bound : ∀ v, (P.choices v).length ≤ width n rows.length := by
    intro v
    change (r v ++ s v).length ≤ rows.length*n + (n+n)*n
    rw [List.length_append]
    apply Nat.add_le_add (br v)
    apply Nat.le_trans (bs v)
    rw [pairs_length]
    apply Nat.mul_le_mul_right
    simp only [sides,List.length_append,List.length_map]
    exact Nat.add_le_add small small
  have length : P.marks.length ≤ n+n + (n+n) + W.nodes.length := by
    change marks.length ≤ _
    simp only [marks,sides,List.length_append,List.length_ofFn,List.length_map]
    omega
  have depth (p : Term rank n) (m : p.eval η ∈ P.marks) :
      ((P.project p).eval P.witness).depth ≤ limit n W.nodes.length rows.length :=
    Nat.le_trans (P.depth _ bound _ m) (Nat.mul_le_mul_right _ length)
  have eq : sides (project P E) = (sides E).map P.project := by
    simp only [sides,project,List.map_append,List.map_map]
    rfl
  have fixed : ∀ t ∈ W.nodes, P.project t = t := by
    intro t
    induction t with
    | hole => exact fun _ => P.hole _
    | node g args ih =>
      intro m
      rw [P.keep (show P.fixed (eval η (node g args)) from ⟨g,args,m,rfl⟩)]
      congr 1
      funext i
      exact ih i (W.closed m i)
  refine ⟨P,?_,?_,⟨⟨?_,?_⟩,?_⟩,⟨P.witness,(project_holds ..).mpr (P.consistency h),?_⟩,?_⟩
  · exact fun i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  · exact fun t m i => keep P (fun _ _ hm => List.mem_append_right _ hm)
      (t,i) (pairs_iff.mpr m)
  · simpa only [project,List.length_map] using small
  · rw [eq,List.forall_mem_map]
    exact fun t m => Decision.within_eval (depth t (side t m))
  · rw [eq,List.forall_mem_map]
    intro t _
    refine project_uses P _ (fun _ m => List.mem_append_left _ m) ?_ t
    rintro g xs ⟨f,args,m,e⟩
    cases (Tree.node.inj e).1
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,m,rfl⟩)
  · exact fun i => (accepts_written W fixed (pre i) _).mp (P.consistency (d i))
  · intro i θ hit a
    obtain ⟨ps,record,solved⟩ := (byRow i).choose_spec.2.2 P.choices
      (fun _ _ m => List.mem_append_left _ (keepRow i (all i) _ _ m))
    have e := (project_holds ..).mp hit
    have f := (accepts_written W fixed (pre i) _).mpr a
    exact (accepts_written W fixed (post i) _).mp (P.relevance θ record solved
      (fun j m => (List.mem_append.mp m).elim (e j) (f j)))

end JCA.Designated.Family
