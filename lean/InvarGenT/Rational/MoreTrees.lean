import InvarGenT.Rational.Collisions

namespace InvarGenT.Rational
variable {S : Signature} {A B : Axis}

namespace Rebuild
variable {r : Rebuild S A B} {x z : Tree S A} {y w : Tree S B} {d : Nat}

def related (r : Rebuild S A B) (d : Nat) (x : Tree S A) (y : Tree S B) :=
  (x,y) ∈ r.old d ∨ (x ∈ r.nodes ∧ y = r.run x)

theorem relate (r : Rebuild S A B) (t : Tree S A) (all : marks d t = r.nodes)
    (m : (x,y) ∈ visible d ((t,r.run t) :: r.roots)) : r.related d x y := by
  rw [visible,List.flatMap_cons] at m
  rcases List.mem_append.mp m with current|old
  · obtain ⟨p,mp,eq⟩ := List.mem_map.mp current
    cases eq
    exact .inr ⟨by rw [← all]; exact List.mem_map.mpr ⟨_,mp,rfl⟩,r.walk_eq d t all mp⟩
  · exact .inl old

private theorem mixed (ok : r.Correct) (room : d + r.nodes.length ≤ r.horizon)
    (m : (x,y) ∈ r.old d) (n : z ∈ r.nodes) : x = z ↔ y = r.run z := by
  have bound := Tree.remaining_le r.nodes z
  constructor
  · rintro rfl
    exact (preserve ok m (by omega)).symm
  · intro eq
    exact (reflect ok (.inl n) m (Nat.le_trans (by omega : d + Tree.remaining r.nodes z ≤ r.horizon)
      (Nat.le_add_right _ _)) eq.symm).symm

theorem related_eq (ok : r.Correct) (room : d + r.nodes.length ≤ r.horizon)
    (m : r.related d x y) (n : r.related d z w) : x = z ↔ y = w := by
  have le : d ≤ r.depth := by unfold depth; omega
  rcases m with old|⟨mx,rfl⟩ <;> rcases n with prev|⟨mz,rfl⟩
  · exact ok.same (deep le old) (deep le prev)
  · exact mixed ok room old mz
  · rw [eq_comm (a := x),eq_comm (a := r.run x)]
    exact mixed ok room prev mx
  · exact ⟨congrArg _,injective ok (.inl mx) (.inl mz)⟩

theorem expanded {b : Nat} {ps : Pairs A B} (ok : r.Correct)
    (room : d + r.nodes.length ≤ r.horizon) (all : marks d x = r.nodes)
    (obs : Parallel b r.points) (covered : ∀ p ∈ ps, p ∈ r.points) :
    Frame d b ((x,r.run x) :: r.roots) ps := by
  have le : d ≤ r.depth := by unfold depth; omega
  constructor
  · intro s t m
    rcases r.relate x all m with old|⟨ms,rfl⟩
    · exact ok.tags (deep le old)
    · exact (run_tag ms).symm
  · exact fun m n => related_eq ok room (r.relate x all m) (r.relate x all n)
  · apply obs.restrict (Nat.le_refl _)
    intro p mp
    rcases List.mem_append.mp mp with var|lab
    · exact covered p var
    obtain ⟨⟨s,t⟩,m,hit⟩ := List.mem_flatMap.mp lab
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp hit
    have hi := List.mem_range.mp mi
    rcases r.relate x all m with old|⟨ms,rfl⟩
    · exact ok.labels _ (field_label (deep le old) hi)
    · exact correct_field ok ms hi

end Rebuild
end InvarGenT.Rational

namespace InvarGenT.Rational
variable {S : Signature} {A B : Axis}

theorem fields_length (xs : List (Tree S A)) : (fields xs).length = xs.length * S.bound := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    unfold fields at *
    simp [ih,Nat.add_mul,Nat.add_comm]

def Signature.observe (S : Signature) (d : Nat) :=
  d + (S.paths d).length + (S.paths d).length

def Signature.prepare (S : Signature) (d b : Nat) :=
  Parallel.need (max 6 b) ((S.paths d).length * S.bound)

namespace Frame
variable {T : Roots S A B} {ps : Pairs A B} {d b : Nat}

/-- Extending the environment by an arbitrary finite type needs only
    a bounded window into the old one. Neither bound depends on the size
    or number of the previously assigned types. -/
theorem add_tree (numeric : ∃ k, 0 < S.fields k)
    (h : Frame (S.observe d) (S.prepare d b) T ps) (t : Tree S A) :
    ∃ u : Tree S B, Frame d b ((t,u) :: T) ps := by
  classical
  let ns := marks d t
  have len : ns.length = (S.paths d).length := List.length_map _
  have size : (fields ns).length = (S.paths d).length * S.bound := by
    rw [fields_length,len]
  have obs := h.tests
  rw [Signature.prepare,← size] at obs
  obtain ⟨qs,tests,incl,labels⟩ := Parallel.add_many (fields ns) obs
  have map (x : A.V) : ∃ y : B.V, x ∈ fields ns → (x,y) ∈ qs := by
    by_cases m : x ∈ fields ns
    · obtain ⟨y,mem⟩ := labels x m
      exact ⟨y,fun _ => mem⟩
    · exact ⟨B.cast 0,fun hit => (m hit).elim⟩
  obtain ⟨fresh,unused,inj⟩ := B.fresh (frontier ns) (qs.map Prod.snd)
  obtain ⟨live,pos⟩ := numeric
  let r : Rebuild S A B := ⟨ns,T,d+ns.length,live,pos,qs,
    fun x => Classical.choose (map x),fresh⟩
  have depth : r.depth = S.observe d := by simp [Rebuild.depth,r,Signature.observe,len]
  have ok : r.Correct := by
    constructor
    · rw [depth]; exact h.tags
    · rw [depth]; exact h.same
    · rw [depth]; exact fun _ m => incl _ (List.mem_append_right _ m)
    · exact fun x m => Classical.choose_spec (map x) m
    · exact tests.equal (Nat.le_max_left _ _)
    · exact unused
    · exact inj
  exact ⟨r.run t,Rebuild.expanded ok (Nat.le_refl _) rfl
    (tests.restrict (Nat.le_max_right _ _) (fun _ m => m))
    (fun _ m => incl _ (List.mem_append_left _ m))⟩

end Frame
end InvarGenT.Rational
