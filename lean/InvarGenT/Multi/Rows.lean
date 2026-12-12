import InvarGenT.Multi.Semantics

namespace InvarGenT.Lattice.Multi

variable {α : Type} [DecidableEq α]

def unique : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then unique xs else x :: unique xs

@[simp] theorem mem_unique (x : α) (xs : List α) : x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases m : y ∈ ys
    · rw [unique, if_pos m, ih, List.mem_cons]
      exact ⟨Or.inr, fun h => h.elim (fun e => e.symm ▸ m) id⟩
    · simp [unique,m,ih]

theorem nodup_unique (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rw [unique]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by simpa,ih⟩

theorem unique_length (xs : List α) : (unique xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [unique]
    split <;> simp only [List.length_cons] <;> omega

namespace Task
variable {p : Order} (D : Task p)

/-- Names in an overwritten leaf do not need input bits unless the
    original premise read them. Names only in a scope can be dropped. -/
def inputs := unique (Point.names D.pre ++
  (Point.names D.goals).filter (fun x => decide (x ∉ D.hidden)))

def active := unique (D.hidden.filter (fun x => decide (x ∈ Point.names D.goals)))

def visible (x : Name) := unique ((D.available x).filter (fun y => decide (y ∈ D.inputs)))

@[simp] theorem mem_active (x : Name) :
    x ∈ D.active ↔ x ∈ D.hidden ∧ x ∈ Point.names D.goals := by simp [active]

@[simp] theorem mem_visible (x y : Name) :
    y ∈ D.visible x ↔ y ∈ D.available x ∧ y ∈ D.inputs := by simp [visible]

theorem pre_covered (x : Name) (h : x ∈ Point.names D.pre) : x ∈ D.inputs :=
  (mem_unique ..).mpr (List.mem_append_left _ h)

theorem goal_covered (x : Name) (h : x ∈ Point.names D.goals) (pub : x ∉ D.hidden) :
    x ∈ D.inputs :=
  (mem_unique ..).mpr (List.mem_append_right _ (List.mem_filter.mpr ⟨h,decide_eq_true pub⟩))

def rows := (Point.samples p D.inputs).filter fun v => v.check D.pre

theorem admitted {v : Point p} (m : v ∈ D.rows) : v.satisfies D.pre :=
  (Point.check_iff ..).mp (List.mem_filter.mp m).2

theorem representative (v : Point p) (h : v.satisfies D.pre) :
    ∃ u ∈ D.rows, Point.Same D.inputs v u := by
  obtain ⟨u,m,eq⟩ := v.sample D.inputs
  refine ⟨u,List.mem_filter.mpr ⟨m,?_⟩,eq⟩
  rw [← (eq.sub D.pre_covered).check]
  exact (Point.check_iff ..).mpr h

/-- Visible data and the values of the active witnesses determine
    every comparison in the conclusion. -/
theorem same_result {v u : Point p} (h : Point.Same D.inputs v u)
    {f g : Name → Bool} (agree : ∀ x ∈ D.active, f x = g x) :
    (D.write v f).satisfies D.goals ↔ (D.write u g).satisfies D.goals := by
  have same : Point.Same (Point.names D.goals) (D.write v f) (D.write u g) := by
    refine ⟨h.1,fun x mem => ?_⟩
    by_cases hidden : x ∈ D.hidden
    · simp only [write,if_pos hidden]
      exact agree x ((D.mem_active x).mpr ⟨hidden,mem⟩)
    · simp only [write,if_neg hidden]
      exact h.2 x (D.goal_covered x mem hidden)
  rw [← Point.check_iff,← Point.check_iff,same.check]

/-- Reuse the premise rows to check all principal generator cuts. This
    avoids enumerating an assignment of full bitvectors to the names. -/
def live : Reading → Bool
  | .finiteJoins =>
    !D.rows.isEmpty &&
      (Search.generators p).all fun i =>
        D.rows.any fun v =>
          (Search.generators p).all fun j => v.w.val.getMsbD j == p.le i j
  | .pairs => Pair.satisfiable D.pre

theorem live_iff (r : Reading) : D.live r ↔ r.Live D.pre := by
  cases r with
  | pairs => exact Pair.satisfiable_iff _
  | finiteJoins =>
    change _ ↔ Satisfiable D.pre
    rw [Lattice.live_iff]
    have mem (i : Fin p.k) : i ∈ Search.generators p := List.mem_ofFn.mpr ⟨i,rfl⟩
    simp only [live,Bool.and_eq_true,List.all_eq_true,List.any_eq_true,mem,true_implies,
      beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff]
    constructor
    · rintro ⟨existsRow,all⟩
      constructor
      · intro i
        obtain ⟨u,m,yes⟩ := all i
        exact ⟨u,fun j hj => yes ⟨j,hj⟩,D.admitted m⟩
      · obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil _ existsRow
        exact ⟨v,D.admitted m⟩
    · rintro ⟨all,v,yes⟩
      obtain ⟨u,m,_⟩ := D.representative v yes
      refine ⟨List.ne_nil_of_mem m, fun i => ?_⟩
      obtain ⟨w,pr,ok⟩ := all i
      obtain ⟨z,mem,same⟩ := D.representative w ok
      exact ⟨z,mem,fun j => by rw [← same.1]; exact pr j j.isLt⟩

end Task
end InvarGenT.Lattice.Multi
