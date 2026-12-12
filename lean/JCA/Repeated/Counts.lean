import JCA.Repeated.Layout
namespace JCA.Repeated
open Pattern LinearExamples Certificate

variable {h p : Nat} {S : Type} {r : S → Nat}

private theorem count_one {V : Type} [BEq V] [LawfulBEq V] (v : V) (xs : List V)
    (nd : xs.Nodup) (mem : v ∈ xs) : xs.count v = 1 := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    by_cases eq : y = v
    · subst y
      simp [List.count_cons,List.count_eq_zero_of_not_mem ne]
    · rw [List.count_cons,ih nd ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))]
      simp [eq]

theorem roster_count (x : Names h p) : (names (h+p+2)).count x = 1 :=
  count_one x _ (coords _).unique (mem_names x)

private theorem lift_vars {B : Type} (a : Tree r) : (lift a : Pattern r B).vars = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun x => by simp

def blanks (h : Nat) (right : Fin p → Tree r) :=
  (names (h+p+2)).flatMap (fun x => (sample h right x).vars)

theorem saved_count (h : Nat) (right : Fin p → Tree r) :
    (blanks h right).count none = 2 := by
  have at_coord (x : Names h p) :
      (sample h right x).vars.count none =
        (if x = savedAt h p then 1 else 0) + (if x = outputAt h p then 1 else 0) := by
    apply by_coord x
    intro c
    have at_z : pos c = savedAt h p ↔ c = .saved :=
      ⟨fun eq => by simpa [savedAt] using congrArg unpack eq,fun eq => eq ▸ rfl⟩
    have at_y : pos c = outputAt h p ↔ c = .output :=
      ⟨fun eq => by simpa [outputAt] using congrArg unpack eq,fun eq => eq ▸ rfl⟩
    cases c <;> simp [sample,vars,lift_vars,at_z,at_y]
  have add (xs : List (Names h p)) :
      (xs.flatMap fun x => (sample h right x).vars).count none =
        xs.count (savedAt h p) + xs.count (outputAt h p) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.count_append,at_coord,ih,List.count_cons,beq_iff_eq]
      omega
  rw [blanks,add,roster_count,roster_count]

theorem data_count (right : Fin p → Tree r) (i : Fin h) :
    (blanks h right).count (some i) = 1 := by
  have at_coord (x : Names h p) :
      (sample h right x).vars.count (some i) = if x = dataAt p i then 1 else 0 := by
    apply by_coord x
    intro c
    have same : pos c = dataAt p i ↔ c = .data i :=
      ⟨fun eq => by simpa [dataAt] using congrArg unpack eq,fun eq => eq ▸ rfl⟩
    cases c <;> simp [sample,vars,lift_vars,same,List.count_cons]
  have add (xs : List (Names h p)) :
      (xs.flatMap fun x => (sample h right x).vars).count (some i) = xs.count (dataAt p i) := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.flatMap_cons,List.count_append,at_coord,ih,List.count_cons,beq_iff_eq]
      omega
  rw [blanks,add,roster_count]

theorem nonlinear (h : Nat) (right : Fin p → Tree r) :
    ¬ Restricted.Linear (names (h+p+2)) (sample h right) := by
  intro nd
  have two := saved_count h right
  have mem : none ∈ blanks h right := by
    apply Classical.byContradiction
    intro no
    rw [List.count_eq_zero_of_not_mem no] at two
    contradiction
  exact (by decide : 1 ≠ 2) ((count_one none _ nd mem).symm.trans two)

end JCA.Repeated
