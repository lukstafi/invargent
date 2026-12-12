import JCA.Infinite.Approximation

namespace JCA.Infinite.Tree
variable {S I : Type} {rank : S → Nat}
    (δ : I → Σ f : S, Fin (rank f) → I)

/-- The set of states is arbitrary. Reading a finite address always
    terminates, even when the tree has infinitely many subtrees. -/
def coiter (i : I) : Tree rank :=
  ⟨Rational.Tree.observe δ i,by
    refine ⟨fun u => ∃ j, Rational.Tree.observe δ j = u,⟨i,rfl⟩,?_⟩
    rintro _ ⟨j,rfl⟩
    exact ⟨_,_,Rational.Tree.unfold_observe δ j,fun _ => ⟨_,rfl⟩⟩⟩

theorem unfold_coiter (i : I) :
    coiter δ i = node (δ i).1 (fun j => coiter δ ((δ i).2 j)) :=
  Subtype.ext (Rational.Tree.unfold_observe δ i)

/-- A guarded tree equation has a unique solution, without a
    regularity requirement or a finite-state presentation. -/
theorem unique (z : I → Tree rank)
    (run : ∀ i, z i = node (δ i).1 (fun j => z ((δ i).2 j))) :
    z = coiter δ := by
  funext i
  apply ext
  intro p
  induction p generalizing i with
  | nil => rw [run,unfold_coiter]; rfl
  | cons j p ih =>
    rw [run,unfold_coiter]
    simp only [node,Rational.layer]
    split
    · exact ih _
    · rfl

def Closed (xs : List (Tree rank)) :=
  ∀ (f : S) (args : Fin (rank f) → Tree rank), node f args ∈ xs → ∀ j, args j ∈ xs

theorem fixed {xs : List (Tree rank)} (all : Closed xs) {u} (mem : u ∈ xs) :
    lift (approx xs u) = u := by
  apply ext
  intro p
  induction p generalizing u with
  | nil =>
    obtain ⟨_,_,rfl⟩ := cases u
    rw [approx_node mem,lift_node]
    rfl
  | cons j p ih =>
    obtain ⟨f,args,rfl⟩ := cases u
    rw [approx_node mem,lift_node]
    simp only [node,Rational.layer]
    split
    · exact ih (all f args mem _)
    · rfl

/-- Exactly the rational trees fit in finite tables closed under
    taking children. -/
theorem rational_iff (u : Tree rank) :
    (∃ z, u = lift z) ↔ ∃ xs, u ∈ xs ∧ Closed xs := by
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨ts,mem,children⟩ := Rational.Tree.finite z
    refine ⟨ts.map lift,List.mem_map.mpr ⟨_,mem,rfl⟩,?_⟩
    intro f args h j
    obtain ⟨t,holds,eq⟩ := List.mem_map.mp h
    obtain ⟨g,a,rfl⟩ := Rational.Tree.cases t
    rw [lift_node] at eq
    obtain ⟨rfl,heq⟩ := node.inj eq
    cases eq_of_heq heq
    exact List.mem_map.mpr ⟨_,children g a holds j,rfl⟩
  · rintro ⟨ts,mem,closed⟩
    exact ⟨_,(fixed closed mem).symm⟩

end JCA.Infinite.Tree
