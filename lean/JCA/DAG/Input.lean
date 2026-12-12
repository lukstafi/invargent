import JCA.DAG.Wire

namespace JCA.DAG
namespace Codec

def bool : Codec Bool where
  pack b := [b]
  read
    | [] => none
    | b :: t => some (b,t)
  spec s b t := by cases s <;> simp

def prod {α β : Type} (A : Codec α) (B : Codec β) : Codec (α × β) :=
  (sigma (γ := fun _ => β) A (fun _ => B)).via
    (fun p => (p.1,p.2)) (fun p => ⟨p.1,p.2⟩)
    (fun _ => rfl) (fun _ => rfl)

def list {α : Type} (A : Codec α) : Codec (List α) :=
  (sigma (γ := fun k => Vector α k) nat A.vec).via
    (fun p => p.2.toList)
    (fun xs => ⟨xs.length,⟨xs.toArray,List.size_toArray⟩⟩)
    (by
      rintro ⟨_,⟨xs,rfl⟩⟩
      simp)
    (by intro xs; simp)

end Codec
open Codec

variable {q : Nat} (rank : Fin q → Nat)

/-- A complete machine input. Both table dimensions are carried in
    the stream, so parsing requires only the fixed ranked signature. -/
structure Instance (rank : Fin q → Nat) where
  n : Nat
  m : Nat
  u : Mask n
  P : Problem rank n m

def equations (m : Nat) : Codec (Edges (Fin m)) :=
  ((index m).prod (index m)).list

def instanceCodec : Codec (Instance rank) :=
  let fields := fun n m =>
    (bool.vec n).prod (((cell rank n m).vec m).prod ((equations m).prod (equations m)))
  let body := fun n => sigma
    (γ := fun m => Mask n × Table rank n m × Edges (Fin m) × Edges (Fin m))
    nat (fields n)
  (sigma (γ := fun n => Σ m, Mask n × Table rank n m × Edges (Fin m) × Edges (Fin m))
    nat body).via
    (fun | ⟨n,m,u,nodes,D,C⟩ => ⟨n,m,u,⟨nodes,D,C⟩⟩)
    (fun | ⟨n,m,u,⟨nodes,D,C⟩⟩ => ⟨n,m,u,nodes,D,C⟩)
    (fun _ => rfl) (fun _ => rfl)


theorem equations_bounds {m : Nat} (E : Edges (Fin m)) :
    E.length + 1 ≤ ((equations m).pack E).length ∧
    ((equations m).pack E).length ≤ E.length + 1 + E.length * (m+m) := by
  let A := (index m).prod (index m)
  let v : Vector (Fin m × Fin m) E.length := ⟨E.toArray,List.size_toArray⟩
  have le (e : Fin m × Fin m) : (A.pack e).length ≤ m + m := by
    change ((index m).pack e.1 ++ (index m).pack e.2).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (index_size _) (index_size _)
  have bound := A.vec_size le v
  change E.length + 1 ≤ (nat.pack E.length ++ (A.vec E.length).pack v).length ∧
    (nat.pack E.length ++ (A.vec E.length).pack v).length ≤ _
  rw [List.length_append,nat_size]
  omega

def inputBits (q n m d c r : Nat) :=
  (n+1) + (m+1) + n + m * cellBits q n m r +
    (d+1 + d*(m+m)) + (c+1 + c*(m+m))

def Instance.width {rank : Fin q → Nat} (I : Instance rank) :=
  I.n + I.m + I.P.assumptions.length + I.P.goals.length

theorem instance_bounds {r : Nat} (arity : ∀ g, rank g ≤ r) (I : Instance rank) :
    I.width ≤ ((instanceCodec rank).pack I).length ∧
    ((instanceCodec rank).pack I).length ≤
      inputBits q I.n I.m I.P.assumptions.length I.P.goals.length r := by
  obtain ⟨n,m,u,⟨t,D,C⟩⟩ := I
  have shape :
      (instanceCodec rank).pack ⟨n,m,u,⟨t,D,C⟩⟩ =
        nat.pack n ++ (nat.pack m ++ ((bool.vec n).pack u ++
          (((cell rank n m).vec m).pack t ++
          ((equations m).pack D ++ (equations m).pack C)))) := rfl
  have mask := bool.vec_size (b := 1) (by intro b; exact Nat.le_refl _) u
  have table := (cell rank n m).vec_size (cell_size rank arity (Nat.le_refl m)) t
  have ds := equations_bounds D
  have cs := equations_bounds C
  simp only [shape,Instance.width,List.length_append,nat_size,inputBits]
  omega

end JCA.DAG
