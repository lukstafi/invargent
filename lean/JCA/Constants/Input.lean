import JCA.Constants.Witness

namespace JCA.Constants.Verifier
open DAG

variable {q n m t : Nat} (rank : Fin q → Nat)

/-- One shared signature table and an arbitrary number of implications. -/
structure Query (rank : Fin q → Nat) where
  n : Nat
  m : Nat
  t : Nat
  u : Mask n
  F : Family rank n m t

abbrev Matrix (m t : Nat) := Vector (Edges (Fin m)) t

def query : Codec (Query rank) :=
  let fields := fun n m t =>
    (Codec.bool.vec n).prod (((cell rank n m).vec m).prod
      (((DAG.equations m).vec t).prod ((DAG.equations m).vec t)))
  let many := fun n m => Codec.sigma
    (γ := fun t => Mask n × Table rank n m × Matrix m t × Matrix m t)
    Codec.nat (fields n m)
  let body := fun n => Codec.sigma
    (γ := fun m => Σ t, Mask n × Table rank n m × Matrix m t × Matrix m t)
    Codec.nat (many n)
  (Codec.sigma
    (γ := fun n => Σ m t, Mask n × Table rank n m × Matrix m t × Matrix m t)
    Codec.nat body).via
    (fun | ⟨n,m,t,u,nodes,D,C⟩ => ⟨n,m,t,u,⟨nodes,D,C⟩⟩)
    (fun | ⟨n,m,t,u,⟨nodes,D,C⟩⟩ => ⟨n,m,t,u,nodes,D,C⟩)
    (fun _ => rfl) (fun _ => rfl)

def queryRate :=
  let es := Reader.vecRate (Reader.listRate Reader.edgeRate)
  let data := Reader.prodRate (Reader.vecRate 1)
    (Reader.prodRate Reader.tableRate (Reader.prodRate es es))
  Reader.sigmaRate 1 (Reader.sigmaRate 1 (Reader.sigmaRate 1 data)) + 1

def readMatrix (m t : Nat) : Reader ((DAG.equations m).vec t).read
    (Reader.vecRate (Reader.listRate Reader.edgeRate)) :=
  Reader.vec (Reader.readEdges m) (fun e =>
    Nat.lt_of_lt_of_le (Nat.succ_pos _) (equations_bounds e).1) t

def readQuery : Reader (query rank).read queryRate :=
  Reader.via (Reader.sigma Reader.nat (fun n => Reader.sigma Reader.nat fun m =>
    Reader.sigma Reader.nat fun t =>
      Reader.prod (Reader.vec Reader.bool (by intro; exact Nat.succ_pos _) n)
        (Reader.prod (Reader.readTable rank n m)
          (Reader.prod (readMatrix m t) (readMatrix m t)))))

theorem matrix_size (v : Matrix m t) :
    let d := ((Family.rows t).flatMap v.get).length
    let l := (((DAG.equations m).vec t).pack v).length
    d + t ≤ l ∧ l ≤ d + t + d*(m+m) := by
  have eq : v.toList = (Family.rows t).map v.get := by
    apply List.ext_getElem
    · simp [Family.rows]
    intro i _ _
    simp [Family.rows,Space.fin,Vector.get]
  have total : ∀ xs : List (Edges (Fin m)),
      xs.flatten.length + xs.length ≤ (xs.flatMap (DAG.equations m).pack).length ∧
      (xs.flatMap (DAG.equations m).pack).length ≤
        xs.flatten.length + xs.length + xs.flatten.length * (m+m) := by
    intro xs
    induction xs with
    | nil => simp
    | cons e xs ih =>
      have := equations_bounds e
      simp only [List.flatten_cons,List.flatMap_cons,List.length_append,
        List.length_cons,Nat.add_mul]
      omega
  have count := total v.toList
  have flat : v.toList.flatten = (Family.rows t).flatMap v.get := by
    rw [eq,List.flatMap_def]
  rw [flat,Vector.length_toList] at count
  exact count

variable {rank}

def Query.width (I : Query rank) :=
  I.n + I.m + I.t + I.F.pooled.assumptions.length + I.F.pooled.goals.length

def sourceBits (q n m t d c : Nat) :=
  n + 1 + (m+1) + (t+1) + n + m * cellBits q n m 0 +
    (d+t + d*(m+m)) + (c+t + c*(m+m))

theorem query_bounds (only : ∀ s, rank s = 0) (I : Query rank) :
    I.width ≤ ((query rank).pack I).length ∧
    ((query rank).pack I).length ≤ sourceBits q I.n I.m I.t
      I.F.pooled.assumptions.length I.F.pooled.goals.length := by
  obtain ⟨n,m,t,u,⟨nodes,D,C⟩⟩ := I
  have shape :
      (query rank).pack ⟨n,m,t,u,⟨nodes,D,C⟩⟩ =
        Codec.nat.pack n ++ (Codec.nat.pack m ++ (Codec.nat.pack t ++
        ((Codec.bool.vec n).pack u ++ (((cell rank n m).vec m).pack nodes ++
          (((DAG.equations m).vec t).pack D ++
            ((DAG.equations m).vec t).pack C))))) := rfl
  have mask := Codec.bool.vec_size (b := 1) (by intro; exact Nat.le_refl _) u
  have table := (cell rank n m).vec_size (cell_size rank (arity only) (Nat.le_refl m)) nodes
  have ds := matrix_size D
  have cs := matrix_size C
  simp only [shape,Query.width,List.length_append,Codec.nat_size,sourceBits,Family.pooled]
  omega

end JCA.Constants.Verifier
