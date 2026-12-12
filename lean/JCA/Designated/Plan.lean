import JCA.Designated.Preserve

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
    {E D C : System rank n} (W : Written D C)

def width (n : Nat) := n + (n+n)*n

def limit (n m : Nat) := (n+n + (n+n) + m) * (width n + 1)

def pairs (ts : List (Term rank n)) := ts.flatMap fun t => (names n).map fun i => (t,i)

theorem pairs_iff {ts : List (Term rank n)} {a : Term rank n × Fin n} :
    a ∈ pairs ts ↔ a.1 ∈ ts := by
  cases a
  simp [pairs]

theorem pairs_length (ts : List (Term rank n)) : (pairs ts).length = ts.length * n := by
  induction ts with
  | nil => simp [pairs]
  | cons t ts ih =>
    rw [pairs,List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.succ_mul]
    rw [pairs] at ih
    rw [ih]; simp [names,Nat.add_comm]

/-- A plan simultaneously records ordinary pivots and one path per
    required public leaf. Only written constructors of D and C are fixed. -/
theorem marked_plan (A : Alphabet rank) (γ : Inputs rank n) (small : E.length ≤ n)
    (active : Holds (E ++ D) η) :
    ∃ P : Plan η, (∀ i, γ i ∈ P.marks) ∧
      (∀ v, (P.choices v).length ≤ width n) ∧
      P.marks.length ≤ n+n + (n+n) + W.nodes.length ∧ Supports P E ∧
      (∀ t ∈ sides E, ((P.project t).eval P.witness).depth ≤ limit n W.nodes.length) ∧
      (∀ t ∈ W.nodes, ((P.project t).eval P.witness).depth ≤ limit n W.nodes.length) ∧
      (∀ t ∈ W.nodes, P.project t = t) ∧
      ((∀ θ, Holds (E ++ D) θ → Holds C θ) →
        ∀ θ, P.accepts θ (E ++ D) → P.accepts θ C) := by
  let marks := (List.ofFn η ++ List.ofFn γ) ++ (sides E).map (eval η) ++ W.nodes.map (eval η)
  have input (i) : η i ∈ marks :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have side (t) (m : t ∈ sides E) : t.eval η ∈ marks :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩))
  have written (t) (m : t ∈ W.nodes) : t.eval η ∈ marks :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_,m,rfl⟩)
  have roots : Marked (· ∈ marks) η (E ++ D) := by
    intro e mem
    rcases List.mem_append.mp mem with l | r
    · exact side _ (in_sides l).1
    · exact written _ (W.premise _ r).1
  obtain ⟨ps,run,len⟩ := guided_fin active
  obtain ⟨r,cr,br,replay⟩ := collect input roots active run
  obtain ⟨s,cs,bs,keep⟩ := support_requests A (pairs (sides E))
    (fun t m => side _ (pairs_iff.mp m)) input
  obtain ⟨packing⟩ := packing_of A.base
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
  have bound : ∀ v, (P.choices v).length ≤ width n := by
    intro v
    change (r v ++ s v).length ≤ n + (n+n)*n
    rw [List.length_append]
    apply Nat.add_le_add (Nat.le_trans (br v) len)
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
      ((P.project p).eval P.witness).depth ≤ limit n W.nodes.length :=
    Nat.le_trans (P.depth _ bound _ m) (Nat.mul_le_mul_right _ length)
  refine ⟨P,?_,bound,length,?_,fun t m => depth t (side t m),fun t m => depth t (written t m),?_,?_⟩
  · exact fun i => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  · exact fun t m i => keep P (fun _ _ h => List.mem_append_right _ h)
      (t,i) (pairs_iff.mpr m)
  · intro t
    induction t with
    | hole => exact fun _ => P.hole _
    | node g args ih =>
      intro m
      rw [P.keep (show P.fixed (eval η (node g args)) from ⟨g,args,m,rfl⟩)]
      congr 1
      funext i
      exact ih i (W.closed m i)
  · exact fun imp θ => P.relevance θ (replay _ (fun _ _ h => List.mem_append_left _ h))
      ((run.mgu.entails A).mp imp)

end JCA.Designated
