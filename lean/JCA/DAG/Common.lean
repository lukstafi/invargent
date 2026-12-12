import JCA.DAG.Certificate

namespace JCA.DAG
open Certificate
variable {S : Type} {rank : S → Nat} {n m t k r : Nat}

/-- All implications share the same term table. -/
structure Family (rank : S → Nat) (n m t : Nat) where
  nodes : Table rank n m
  assumptions : Vector (Edges (Fin m)) t
  goals : Vector (Edges (Fin m)) t

namespace Family
variable (F : Family rank n m t)

def row (i : Fin t) : Problem rank n m :=
  ⟨F.nodes,F.assumptions.get i,F.goals.get i⟩

def rows (t : Nat) := (Space.fin t).list

def pooled : Problem rank n m :=
  ⟨F.nodes,(rows t).flatMap F.assumptions.get,(rows t).flatMap F.goals.get⟩

def activation : Problem rank n m :=
  ⟨F.nodes,(rows t).flatMap F.assumptions.get,[]⟩

def Represents (D C : Fin t → Constraint rank (Fin n)) :=
  ∃ a, (graph F.nodes).Denotes a ∧
    (∀ i, readEdges a (F.assumptions.get i) = D i) ∧
    (∀ i, readEdges a (F.goals.get i) = C i)

variable {F} {D C : Fin t → Constraint rank (Fin n)}

theorem Represents.row (h : F.Represents D C) (i : Fin t) :
    (F.row i).Represents (D i) (C i) := by
  obtain ⟨a,ok,d,c⟩ := h
  exact ⟨a,ok,d i,c i⟩

theorem Represents.pooled (h : F.Represents D C) :
    F.pooled.Represents (Certificate.joined D (rows t)) (Certificate.joined C (rows t)) := by
  obtain ⟨a,ok,d,c⟩ := h
  refine ⟨a,ok,?_,?_⟩
  · simp only [Family.pooled,Certificate.joined,readEdges,List.map_flatMap]
    exact congrArg (List.flatMap · (rows t)) (funext d)
  · simp only [Family.pooled,Certificate.joined,readEdges,List.map_flatMap]
    exact congrArg (List.flatMap · (rows t)) (funext c)

theorem Represents.activation (h : F.Represents D C) :
    F.activation.Represents (Certificate.joined D (rows t)) [] := by
  obtain ⟨a,ok,d,_⟩ := h.pooled
  exact ⟨a,ok,d,rfl⟩

variable [DecidableEq S]

/-- Pool only for consistency. Each conclusion must still follow from
    its own premise under the very same strategy. -/
def verify (u : Mask n) (F : Family rank n m t) (B : Plan rank n k) :=
  check u F.activation B && (rows t).all fun i => check u (F.row i) B

theorem verify_iff (A : Alphabet rank) (u : Mask n) (h : F.Represents D C)
    {B : Plan rank n k} {b : Bodies rank n} (db : B.Realizes b) :
    verify u F B ↔ Strategy (universal u) b ∧
      (∃ μ, MGU ((Certificate.joined D (rows t)).map (Eqn.map b)) μ) ∧
      ∀ i, Checks (D i) (C i) b := by
  have pooled := check_iff_of_realizes A u h.activation db
  have empty : Checks (Certificate.joined D (rows t)) [] b ↔
      ∃ μ, MGU ((Certificate.joined D (rows t)).map (Eqn.map b)) μ := by
    simp [Checks,Unifies]
  rw [empty] at pooled
  rw [verify,Bool.and_eq_true,pooled,rows,Space.all]
  exact ⟨fun ⟨⟨s,a⟩,each⟩ => ⟨s,a,fun i =>
    ((check_iff_of_realizes A u (h.row i) db).mp (each i)).2⟩,
    fun ⟨s,a,each⟩ => ⟨⟨s,a⟩,fun i =>
      (check_iff_of_realizes A u (h.row i) db).mpr ⟨s,each i⟩⟩⟩

/-- The common-witness upper bound with an executable graph check on
    one shared strategy. A larger bound also works. -/
theorem certificate (A : Alphabet rank) (u : Mask n) (h : F.Represents D C)
    (arity : ∀ g, rank g ≤ r) {K : Nat} (le : n * volume r (jointDepth n m t) ≤ K) :
    Common (universal u) D C ↔ ∃ k, k ≤ K ∧ ∃ B : Plan rank n k, verify u F B := by
  obtain ⟨W,e⟩ := h.pooled.written
  have complete : ∀ i, i ∈ rows t := (Space.fin t).complete
  have size : (rows t).length = t := Space.fin_length _
  constructor
  · intro yes
    have test := (joint_certificate A _ complete W arity).mp yes
    rw [e,size] at test
    obtain ⟨b,scope,act,each,small⟩ := test
    obtain ⟨j,len,B,db⟩ := has_plan small
    exact ⟨j,Nat.le_trans len le,B,(verify_iff A u h db).mpr ⟨scope,act,each⟩⟩
  · rintro ⟨j,_,B,ok⟩
    have ord := (accepted A ((Bool.and_eq_true ..).mp ok).1).2
    have db : B.Realizes (fun x => ord.expand (B.roots.get x)) := ⟨_,ord.denotes,fun _ => rfl⟩
    obtain ⟨s,a,each⟩ := (verify_iff A u h db).mp ok
    obtain ⟨η,act⟩ := (satisfiable_iff A.base).mpr a
    have active := (all_active complete η).mp act
    exact (joint_iff _ D C A).mpr ⟨_,η,s,fun i =>
      ⟨s,active i,((check_iff A).mpr (each i)).2⟩⟩

theorem monadic_certificate (A : Alphabet rank) (u : Mask n) (h : F.Represents D C)
    (arity : ∀ g, rank g ≤ 1) :
    Common (universal u) D C ↔
      ∃ k, k ≤ n * jointDepth n m t ∧ ∃ B : Plan rank n k, verify u F B :=
  certificate A u h arity (by simp)

theorem general_certificate (A : Alphabet rank) (u : Mask n) (h : F.Represents D C)
    (arity : ∀ g, rank g ≤ r) :
    Common (universal u) D C ↔
      ∃ k, k ≤ n * (r+1)^(jointDepth n m t) ∧ ∃ B : Plan rank n k, verify u F B :=
  certificate A u h arity (Nat.mul_le_mul_left _ (exponential ..))

theorem compatible_certificate (A : Alphabet rank) (u : Mask n) (h : F.Represents D C)
    (arity : ∀ g, rank g ≤ r) (inputs : ∀ i, InputOnly (universal u) (D i))
    (together : ∃ g, ∀ i, Holds (D i) g) :
    HasPrefixAnswer (universal u) D C ↔
      ∃ k, k ≤ n * volume r (jointDepth n m t) ∧ ∃ B : Plan rank n k, verify u F B := by
  rw [compatible _ D C A.base inputs together,certificate A u h arity (Nat.le_refl _)]

end Family
end JCA.DAG
