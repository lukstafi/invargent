import JCA.Certificate.Pool
import JCA.Certificate.Generators.Graph

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}

/-- Size of a complete tree of depth L and arity r. -/
def volume (r : Nat) : Nat → Nat
  | 0 => 0
  | L+1 => 1 + r * volume r L

@[simp] theorem monadic (L : Nat) : volume 1 L = L := by
  induction L <;> simp_all [volume,Nat.add_comm]

theorem exponential (r L : Nat) : volume r L ≤ (r+1)^L := by
  induction L with
  | zero => exact Nat.zero_le _
  | succ L ih =>
    rw [volume,Nat.pow_succ,Nat.mul_succ]
    have a := Nat.mul_le_mul_left r ih
    have b : 0 < (r+1)^L := Nat.pow_pos (Nat.succ_pos _)
    rw [Nat.mul_comm r ((r+1)^L)] at a
    omega

def full : Term rank n → List (Term rank n)
  | .hole x => [.hole x]
  | .node g args => node g args :: (List.ofFn (fun i => full (args i))).flatten

theorem full_root (t : Term rank n) : t ∈ full t := by
  cases t <;> simp [full]

theorem closed_full (t : Term rank n) : Closed (full t) := by
  induction t with
  | hole x =>
    intro g args mem
    simp [full] at mem
  | node g args ih =>
    intro f ys mem i
    rw [full] at mem ⊢
    rcases List.mem_cons.mp mem with h | h
    · cases h
      exact .tail _ (List.mem_flatten.mpr
        ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,full_root _⟩)
    · obtain ⟨_,ms,h⟩ := List.mem_flatten.mp h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ms
      exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ih j h i⟩)

theorem flatten_bound {X : Type} (xs : List (List X)) (k : Nat)
    (h : ∀ x ∈ xs, x.length ≤ k) : xs.flatten.length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have a := ih (fun y m => h y (.tail _ m))
    have b := h _ (.head _)
    omega

theorem full_bound {r L : Nat} (arity : ∀ g, rank g ≤ r)
    (t : Term rank n) (depth : (t.eval η).depth ≤ L) : (full t).length ≤ volume r L := by
  induction t generalizing L with
  | hole x =>
    cases L with
    | zero =>
      cases eq : eval η (hole x) with
      | node => rw [eq,Tree.depth] at depth; omega
    | succ L => simp [volume,full]
  | node g args ih =>
    cases L with
    | zero => rw [eval,Tree.depth] at depth; omega
    | succ L =>
      rw [full,List.length_cons,volume,Nat.add_comm 1]
      apply Nat.succ_le_succ
      apply Nat.le_trans (flatten_bound _ (volume r L) ?_)
      · rw [List.length_ofFn]
        exact Nat.mul_le_mul_right _ (arity g)
      intro xs mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      apply ih j
      have lt := Tree.shallower (g := g) (fun i => (args i).eval η) j
      rw [eval] at depth
      exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt depth)

theorem full_small {B : Bodies rank n} {L r : Nat} (arity : ∀ g, rank g ≤ r)
    (depth : ∀ i, ((B i).eval η).depth ≤ L) : Small B (n * volume r L) := by
  let ts := List.ofFn (fun i => full (B i))
  refine ⟨ts.flatten,?_,?_,?_⟩
  · intro g args mem j
    obtain ⟨s,h,m⟩ := List.mem_flatten.mp mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,closed_full _ m j⟩
  · intro i
    exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,full_root _⟩
  · have len : ts.length = n := List.length_ofFn
    apply Nat.le_trans (flatten_bound ts (volume r L) ?_)
    · exact Nat.mul_le_mul_right _ (Nat.le_of_eq len)
    intro s mem
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
    exact full_bound arity _ (depth i)

end JCA.Certificate

namespace JCA.Certificate
variable {S I : Type} {rank : S → Nat} {n : Nat}
    {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)} {B : Bodies rank n}

theorem all_active {rows : List I} (all : ∀ i, i ∈ rows) (η : Inputs rank n) :
    Holds ((joined D rows).map (Eqn.map B)) η ↔
      ∀ i, Holds ((D i).map (Eqn.map B)) η := by
  simp only [holds_map]
  unfold joined Holds
  constructor
  · exact fun h i e he => h e (List.mem_flatMap.mpr ⟨i,all i,he⟩)
  · intro h e he
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp he
    exact h i e m

/-- The pooled test is one consistency check across all premises plus
    an independent MGU and entailment test for each implication. -/
theorem joint_certificate (A : Alphabet rank) (U : Fin n → Prop)
    {rows : List I} (all : ∀ i, i ∈ rows)
    (W : Written (joined D rows) (joined C rows)) {r : Nat} (arity : ∀ g, rank g ≤ r) :
    Common U D C ↔ ∃ B, Strategy U B ∧
      (∃ μ, MGU ((joined D rows).map (Eqn.map B)) μ) ∧
      (∀ i, Checks (D i) (C i) B) ∧
      Small B (n * volume r (jointDepth n W.nodes.length rows.length)) := by
  rw [joint_iff U D C A]
  constructor
  · rintro ⟨B,η,ok⟩
    obtain ⟨T,t,j,_,depth,_⟩ := joint_shorten A all W ok
    refine ⟨T,j.scope,?_,?_,full_small arity depth⟩
    · exact mgu_of_holds ((all_active all t).mpr (fun i => (j.each i).active))
    · exact fun i => (check_iff A).mp ⟨⟨t,(j.each i).active⟩,(j.each i).relevance⟩
  · rintro ⟨T,scope,sat,each,_⟩
    obtain ⟨t,active⟩ := (satisfiable_iff A.base).mpr sat
    have h := (all_active all t).mp active
    exact ⟨T,t,scope,fun i => ⟨scope,h i,((check_iff A).mpr (each i)).2⟩⟩

end JCA.Certificate
