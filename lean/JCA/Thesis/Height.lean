import JCA.Thesis.Budget

/- A tuple loses one degree of freedom when a shared hole is expanded
   or two holes are identified. Counting *distinct* holes is essential. -/
namespace JCA.Thesis.Tuples
open Classical

variable {S X Y I : Type} {rank : S → Nat}
  (is : List I) (p : Tuple rank I X) (σ : X → Pattern rank Y)

def nodes := sum is (fun i => size (p i))
def holes := is.flatMap fun i => (p i).vars
noncomputable def support := distinct (holes is p)
noncomputable def measure := nodes is p - (support is p).length

theorem mem_support {x : X} :
    x ∈ support is p ↔ ∃ i ∈ is, (p i).occurs x := by
  simp [support,holes,List.mem_flatMap]

theorem hole_bound : (support is p).length ≤ nodes is p := by
  apply Nat.le_trans (distinct_sublist (holes is p)).length_le
  unfold nodes holes
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,List.length_append,sum_cons]
    exact Nat.add_le_add (vars_le (p i)) ih

theorem nodes_sub :
    nodes is (fun i => (p i).sub σ) = nodes is p + sum (holes is p) (cost σ) := by
  unfold nodes holes
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.flatMap_cons,sum_append,sum_cons,sum_cons,size_sub,ih]
    omega

theorem support_sub {y : Y} (mem : y ∈ support is (fun i => (p i).sub σ)) :
    ∃ x ∈ support is p, (σ x).occurs y := by
  obtain ⟨i,hi,occ⟩ := (mem_support ..).mp mem
  obtain ⟨x,hx,hy⟩ := ((p i).occurs_sub σ y).mp occ
  exact ⟨x,(mem_support ..).mpr ⟨i,hi,hx⟩,hy⟩

theorem support_bound :
    (support is (fun i => (p i).sub σ)).length ≤
      ((support is p).flatMap fun x => (σ x).vars).length := by
  apply length_bound (nodup_distinct _)
  intro y mem
  obtain ⟨x,hx,hy⟩ := support_sub is p σ mem
  exact List.mem_flatMap.mpr ⟨x,hx,((σ x).mem_vars y).mpr hy⟩

theorem support_cost : sum (support is p) (cost σ) ≤ sum (holes is p) (cost σ) :=
  sublist_sum (distinct_sublist _) _

theorem monotone (A : Alphabet rank) {q : Tuple rank I Y} (incl : Covers p q) :
    measure is p ≤ measure is q := by
  obtain ⟨τ,e⟩ := (matching A).mp incl
  rw [← funext e]
  have b := budget τ (support is p)
  have h := support_bound is p τ
  have c := support_cost is p τ
  unfold measure
  rw [nodes_sub]
  omega

/-- Equality in the counting argument forces every used hole to be
    renamed to a distinct hole. Invert this renaming on its image. -/
theorem reverse (A : Alphabet rank) (all : ∀ i, i ∈ is)
    (tight : measure is (fun i => (p i).sub σ) ≤ measure is p) :
    Covers (fun i => (p i).sub σ) p := by
  let xs := support is p
  let ys := support is (fun i => (p i).sub σ)
  have b := budget σ xs
  have h := support_bound is p σ
  have c := support_cost is p σ
  have bound := hole_bound is p
  unfold measure at tight
  rw [nodes_sub] at tight
  have bare : ∀ x ∈ xs, ∃ y, σ x = .hole y :=
    budget_tight σ (by unfold xs at *; omega)
  have cap : xs.length ≤ ys.length := by unfold xs ys; omega
  /- No inhabitants of the target variable type are assumed. Use an
     option so that the renaming can be defined off the support. -/
  let name : X → Option Y := fun x => match σ x with
    | .hole y => some y
    | .node .. => none
  have inj {x z : X} (hx : x ∈ xs) (hz : z ∈ xs) (eq : name x = name z) : x = z := by
    cases e : σ x with
    | node =>
      obtain ⟨_,bad⟩ := bare x hx
      rw [bad] at e; contradiction
    | hole y =>
      let f : X → Y := fun u => (name u).getD y
      have cover : ∀ v ∈ ys, ∃ u ∈ xs, f u = v := by
        intro v hv
        obtain ⟨u,hu,occ⟩ := support_sub is p σ hv
        obtain ⟨w,ew⟩ := bare u hu
        rw [ew] at occ
        exact ⟨u,hu,by simp [f,name,ew,show v = w from occ]⟩
      exact injective_at_bound (nodup_distinct _) cover cap hx hz
        (congrArg (fun u => u.getD y) eq)
  intro r inst
  obtain ⟨θ,ok⟩ := inst
  let φ := fun y : Y =>
    if a : ∃ x ∈ xs, name x = some y then θ a.choose else A.base
  refine ⟨φ,?_⟩
  intro i
  rw [Pattern.eval_sub,ok]
  apply Pattern.congr_eval
  intro x occ
  have hx := (mem_support is p).mpr ⟨i,all i,occ⟩
  obtain ⟨y,e⟩ := bare x hx
  have eq : name x = some y := by simp [name,e]
  have a : ∃ u ∈ xs, name u = some y := ⟨x,hx,eq⟩
  have unique := inj hx a.choose_spec.1 (eq.trans a.choose_spec.2.symm)
  simp only [e,Pattern.eval,φ,dif_pos a,← unique]

theorem increases (A : Alphabet rank) (all : ∀ i, i ∈ is)
    {q : Tuple rank I Y} (strict : Strict p q) : measure is p < measure is q := by
  obtain ⟨τ,e⟩ := (matching A).mp strict.1
  have notBack := strict.2
  rw [← funext e] at notBack ⊢
  exact Nat.lt_of_not_ge (fun h => notBack (reverse is p τ A all h))

end JCA.Thesis.Tuples

namespace JCA.Thesis.Tuples

variable {S X I J : Type} {rank : S → Nat}

theorem size_lift (t : Tree rank) :
    size (Pattern.lift t : Pattern rank X) = t.nodes := by
  induction t with
  | node g args ih => simp only [Pattern.lift,size,Tree.nodes,ih]

theorem pinned (is : List I) (p : Tuple rank I X) (A : Alphabet rank)
    {r : I → Tree rank} (h : Instance p r) :
    measure is p ≤ sum is (fun i => (r i).nodes) := by
  let t : Tuple rank I Empty := fun i => Pattern.lift (r i)
  have incl : Covers p t := by
    rintro z ⟨θ,ok⟩
    have eq : z = r := funext (fun i => (ok i).trans (Pattern.eval_lift _ _))
    rw [eq]; exact h
  refine Nat.le_trans (monotone is p A incl) ?_
  unfold measure nodes
  simp only [t,size_lift]
  exact Nat.sub_le _ _

theorem sum_mono {xs : List J} {f g : J → Nat} (h : ∀ j ∈ xs, f j ≤ g j) :
    sum xs f ≤ sum xs g := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [sum_cons,sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun j hj => h j (by simp [hj]))

theorem sum_strict {xs : List J} {f g : J → Nat} (h : ∀ j ∈ xs, f j ≤ g j)
    (lt : ∃ j ∈ xs, f j < g j) : sum xs f < sum xs g := by
  induction xs with
  | nil => simp at lt
  | cons x xs ih =>
    rw [sum_cons,sum_cons]
    have tail (j) (m : j ∈ xs) := h j (by simp [m])
    obtain ⟨j,mem,lt⟩ := lt
    rcases List.mem_cons.mp mem with rfl | hmem
    · exact Nat.add_lt_add_of_lt_of_le lt (sum_mono tail)
    · exact Nat.add_lt_add_of_le_of_lt (h x (by simp)) (ih tail ⟨j,hmem,lt⟩)

variable {Arg : J → Type} {Vars : Nat → J → Type}
    (js : List J) (coords : (j : J) → List (Arg j))
    (chain : (n : Nat) → (j : J) → Tuple rank (Arg j) (Vars n j))

noncomputable def total (n : Nat) := sum js fun j => measure (coords j) (chain n j)

def Step (n : Nat) :=
  (∀ j ∈ js, Covers (chain n j) (chain (n+1) j)) ∧
    ∃ j ∈ js, Strict (chain n j) (chain (n+1) j)

theorem height (A : Alphabet rank) (all : ∀ j i, i ∈ coords j)
    (k : Nat) (steps : ∀ n, n < k → Step js chain n) :
    total js coords chain 0 + k ≤ total js coords chain k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    obtain ⟨incl,j,m,lt⟩ := steps k (by omega)
    have grows : total js coords chain k < total js coords chain (k+1) :=
      sum_strict (fun z hz => monotone _ _ A (incl z hz))
        ⟨j,m,increases _ _ A (all j) lt⟩
    have prev := ih (fun n hn => steps n (by omega))
    omega

/-- The target may itself be a tuple pattern. The initial rank is
    subtracted just once, across all predicates. -/
theorem covered_height (A : Alphabet rank) (all : ∀ j i, i ∈ coords j)
    {Z : J → Type} (target : (j : J) → Tuple rank (Arg j) (Z j))
    (k : Nat) (steps : ∀ n, n < k → Step js chain n)
    (kept : ∀ j ∈ js, Covers (chain k j) (target j)) :
    total js coords chain 0 + k ≤ sum js (fun j => measure (coords j) (target j)) :=
  Nat.le_trans (height js coords chain A all k steps)
    (sum_mono (fun j hj => monotone _ _ A (kept j hj)))

/-- One retained ground instance per predicate suffices for a bound.
    Its size counts nodes after unfolding shared subterms. -/
theorem ground_height (A : Alphabet rank) (all : ∀ j i, i ∈ coords j)
    (r : (j : J) → Arg j → Tree rank)
    (k : Nat) (steps : ∀ n, n < k → Step js chain n)
    (kept : ∀ j ∈ js, Instance (chain k j) (r j)) :
    k ≤ sum js (fun j => sum (coords j) (fun i => (r j i).nodes)) :=
  Nat.le_trans (Nat.le_add_left _ _) (Nat.le_trans (height js coords chain A all k steps)
    (sum_mono (fun j hj => pinned _ _ A (kept j hj))))

end JCA.Thesis.Tuples
