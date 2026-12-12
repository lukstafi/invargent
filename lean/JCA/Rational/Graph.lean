import JCA.Rational.Core

namespace JCA.Rational
variable {S I : Type} {rank : S → Nat}

namespace Tree

theorem finite (t : Tree rank) :
    ∃ xs : List (Tree rank), t ∈ xs ∧ ∀ f a, node f a ∈ xs → ∀ i, a i ∈ xs := by
  obtain ⟨ts,m,closed⟩ := t.property
  let xs := ts.attach.map (fun v => (⟨v.val,ts,v.property,closed⟩ : Tree rank))
  have mem (u : Tree rank) : u ∈ xs ↔ u.val ∈ ts := by
    constructor
    · intro h
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      exact v.property
    · intro h
      exact List.mem_map.mpr ⟨⟨_,h⟩,List.mem_attach _ _,rfl⟩
  refine ⟨xs,(mem t).mpr m,fun f a h i => ?_⟩
  obtain ⟨g,b,e,c⟩ := closed _ ((mem _).mp h)
  let u := fun j => (⟨b j,ts,c j,closed⟩ : Tree rank)
  have eq : node f a = node g u := Subtype.ext e
  obtain rfl := (node.inj eq).1
  obtain rfl := eq_of_heq (node.inj eq).2
  exact (mem _).mpr (c i)

noncomputable def descendants (t : Tree rank) := (finite t).choose

theorem mem_descendants (t : Tree rank) : t ∈ descendants t :=
  (finite t).choose_spec.1

theorem descendants_child {t : Tree rank} {g : S} {args : Fin (rank g) → Tree rank}
    (h : node g args ∈ descendants t) (i : Fin (rank g)) : args i ∈ descendants t :=
  (finite t).choose_spec.2 g args h i

variable (δ : I → Σ f, Fin (rank f) → I) (xs : List I) (all : ∀ i, i ∈ xs)

def observe (i : I) : View S
  | [] => some (δ i).1
  | j :: path => if h : j < rank (δ i).1 then observe ((δ i).2 ⟨j,h⟩) path else none

theorem unfold_observe (i : I) :
    observe δ i = layer (δ i).1 (fun j => observe δ ((δ i).2 j)) := by
  funext path
  cases path <;> simp [observe,layer]

include all in
theorem regular (i : I) : Regular rank (observe δ i) := by
  refine ⟨xs.map (observe δ),List.mem_map.mpr ⟨i,all _,rfl⟩,?_⟩
  intro u m
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
  exact ⟨_,_,unfold_observe δ j,fun _ => List.mem_map.mpr ⟨_,all _,rfl⟩⟩

def coiter (i : I) : Tree rank := ⟨observe δ i,regular δ xs all i⟩

theorem unfold_coiter (i : I) :
    coiter δ xs all i = node (δ i).1 (fun j => coiter δ xs all ((δ i).2 j)) :=
  Subtype.ext (unfold_observe δ i)

end Tree

end JCA.Rational
