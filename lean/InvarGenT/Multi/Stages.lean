import InvarGenT.Multi.Solve

/- An implementation may bind witnesses one by one and substitute
   earlier bindings. The order below is a stack, newest name first. -/
namespace InvarGenT.Lattice.Multi.Task
variable {p : Order} (D : Task p)

/-- A reference to another output must point to an older binding.
    Its visible scope must fit in the current scope. -/
def Legal (t : Terms p) : List Name → Prop
  | [] => True
  | x :: xs => Legal t xs ∧ x ∈ D.hidden ∧ D.Fits x (t x) ∧
      ∀ y ∈ (t x).reads, y ∈ D.hidden → y ∈ xs

def expand (t : Terms p) : List Name → Terms p
  | [] => Tree.name
  | x :: xs =>
    let u := expand t xs
    fun y => if y = x then D.subst u (t x) else u y

def run (a : Model p) (ρ : Name → a.d.V) (t : Terms p) : List Name → Name → a.d.V
  | [] => ρ
  | x :: xs =>
    let τ := run a ρ t xs
    fun y => if y = x then (t x).eval a τ else τ y

def Staged (r : Reading) (stack : List Name) :=
  ∃ t, D.Legal t stack ∧ ∀ a : Model p, r.accepts a → ∀ ρ, Satisfies a ρ D.pre →
    Satisfies a (run a ρ t stack) D.goals

variable {D} {t : Terms p} {xs : List Name}

theorem expand_scope (h : D.Legal t xs) :
    ∀ x ∈ xs, (D.expand t xs x).InScope (D.available x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨tail,_,fits,prior⟩ := h
    intro y my
    by_cases eq : y = x
    · subst y
      rw [expand]
      simp only [if_true]
      exact D.subst_scope_on x _ (fun z m h => ih tail _ (prior z m h)) fits
    · simpa only [expand,if_neg eq] using ih tail y ((List.mem_cons.mp my).resolve_left eq)

theorem expand_run (h : D.Legal t xs) (a : Model p) (ρ : Name → a.d.V) :
    D.assign a ρ (D.expand t xs) = run a ρ t xs := by
  induction xs with
  | nil =>
    funext x
    simp [assign,expand,Tree.eval,run]
  | cons x xs ih =>
    obtain ⟨tail,mem,_⟩ := h
    funext y
    rw [run]
    by_cases eq : y = x
    · subst y
      simp only [assign,if_pos mem,expand,if_true,D.eval_subst]
      rw [ih tail]
    · simpa only [assign,expand,if_neg eq] using congrFun (ih tail) y

theorem legal (sc : D.Scoped t) (all : ∀ x ∈ xs, x ∈ D.hidden) : D.Legal t xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨mem,rest⟩ := List.forall_mem_cons.mp all
    refine ⟨ih rest,mem,?_,?_⟩
    · intro y m
      have hy := sc x mem y m
      rw [if_neg (of_decide_eq_true (List.mem_filter.mp hy).2)]
      exact hy
    · exact fun y m my => (of_decide_eq_true (List.mem_filter.mp (sc x mem y m)).2 my).elim

theorem subst_unchanged (u : Terms p) (s : Tree p) (free : ∀ y ∈ s.reads, y ∉ D.hidden) :
    D.subst u s = s := by
  induction s with
  | name x => rw [subst,if_neg (free x (.head _))]
  | join l r ih jh | meet l r ih jh =>
    rw [Tree.reads,List.forall_mem_append] at free
    rw [subst,ih free.1,jh free.2]
  | _ => rfl

theorem already_flat (sc : D.Scoped t) {x : Name} (hx : x ∈ D.hidden) (m : x ∈ xs) :
    D.expand t xs x = t x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : x = y
    · subst y
      simp only [expand,if_true]
      exact subst_unchanged _ _ (fun _ h => of_decide_eq_true
        (List.mem_filter.mp (sc _ hx _ h)).2)
    · simpa only [expand,if_neg eq] using ih ((List.mem_cons.mp m).resolve_left eq)

/-- For any order of the bindings, staged and simultaneous synthesis
    have exactly the same solvable instances under this scope discipline. -/
theorem staged_iff (all : ∀ x, x ∈ xs ↔ x ∈ D.hidden) (r : Reading) :
    D.Staged r xs ↔ D.Solvable r := by
  constructor
  · rintro ⟨t,h,ok⟩
    refine ⟨D.expand t xs,fun x m => expand_scope h _ ((all _).mpr m),fun a model ρ pre => ?_⟩
    rw [expand_run h]
    exact ok a model ρ pre
  · rintro ⟨t,sc,ok⟩
    have h := legal sc (fun x m => (all x).mp m)
    refine ⟨t,h,fun a model ρ pre => ?_⟩
    have same : D.assign a ρ (D.expand t xs) = D.assign a ρ t := by
      funext x
      by_cases hx : x ∈ D.hidden
      · simp only [assign,already_flat sc hx ((all _).mpr hx)]
      · simp [assign,hx]
    rw [← expand_run h,same]
    exact ok a model ρ pre

theorem solve_staged (all : ∀ x, x ∈ xs ↔ x ∈ D.hidden) (r : Reading) (budget : Nat) :
    (D.solve r budget).isSome ↔ D.Staged r xs := by
  rw [D.solve_iff,staged_iff all]

end InvarGenT.Lattice.Multi.Task
