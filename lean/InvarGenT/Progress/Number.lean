import InvarGenT.Progress.Inventory

namespace InvarGenT.Progress.Inventory

def table (xs : List Entry) (idx : Entry → Nat) : Table where
  tag k := idx (.block k)
  code e := idx (.fn e)
  blockAt i := match xs[i]? with
    | some (.block k) => some k
    | _ => none
  fnAt i := match xs[i]? with
    | some (.fn e) => some e
    | _ => none

def Numbering (xs : List Entry) (idx : Entry → Nat) :=
  ∀ x ∈ xs, xs[idx x]? = some x

variable {xs : List Entry} {idx : Entry → Nat}

theorem Numbering.supports (h : Numbering xs idx) :
    ∀ x ∈ xs, known (table xs idx).scope x := by
  intro x hx
  cases x <;> simp only [known,Table.scope,table,h _ hx]

theorem Numbering.closed (h : Numbering xs idx)
    (hs : ∀ x ∈ xs, ready (table xs idx).scope x) : (table xs idx).Closed := by
  constructor
  · intro i k eq
    simp only [table] at eq
    split at eq
    · rename_i b found
      cases eq
      exact h.supports _ (List.mem_of_getElem? found)
    · contradiction
  · intro i e eq
    simp only [table] at eq
    split at eq
    · rename_i a found
      cases eq
      exact hs _ (List.mem_of_getElem? found)
    · contradiction

/-- Numbering is a local obligation on a finite list. An extensional
    numbering always exists, even for semantic declarations without
    computable equality. Concrete examples use executable keys. -/
theorem numbering (xs : List Entry) : ∃ idx, Numbering xs idx := by
  classical
  have pos (x) (hx : x ∈ xs) : ∃ i : Nat, xs[i]? = some x := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    exact ⟨i.val, List.getElem?_eq_getElem i.isLt⟩
  exact ⟨fun x => if h : x ∈ xs then (pos x h).choose else 0,
    fun x hx => by simp only [dif_pos hx]; exact (pos x hx).choose_spec⟩

theorem expression {e} (shape : any.admits e) (h : Numbering (expr e) idx) :
    let d := table (expr e) idx
    d.Closed ∧ d.scope.admits e := by
  have ok := admit shape h.supports
  exact ⟨h.closed (expr_ready ok),ok⟩

theorem admit_item {s : Scope} {i} (shape : any.item i) (h : ∀ x ∈ item i, known s x) :
    s.item i := by
  cases i with
  | prim => trivial
  | define p _ rhs _ =>
    rw [item,List.forall_mem_append] at h
    exact ⟨pattern_ok h.1,admit shape.2 h.2⟩
  | recursive _ _ rhs tests =>
    rw [item,List.forall_mem_append,List.forall_mem_flatMap] at h
    exact ⟨shape.1,admit shape.2.1 h.1,fun e he => admit (shape.2.2 e he) (h.2 e he)⟩

theorem item_ready {s : Scope} {i} (h : s.item i) : ∀ x ∈ item i, ready s x := by
  cases i with
  | prim => simp [item]
  | define p _ rhs _ => rw [item,List.forall_mem_append]; exact ⟨pattern_ready s p,expr_ready h.2⟩
  | recursive _ _ rhs tests =>
    rw [item,List.forall_mem_append,List.forall_mem_flatMap]
    exact ⟨expr_ready h.2.1,fun e he => expr_ready (h.2.2 e he)⟩

theorem program {items} (shape : any.program items)
    (h : Numbering (items.flatMap item) idx) :
    let d := table (items.flatMap item) idx
    d.Closed ∧ d.scope.program items := by
  have present := List.forall_mem_flatMap.mp h.supports
  have ok := fun i hi => admit_item (shape i hi) (present i hi)
  exact ⟨h.closed (List.forall_mem_flatMap.mpr fun i hi => item_ready (ok i hi)),ok⟩

theorem enough_storage {items} (shape : any.program items) :
    ∃ d : Table, d.scope.program items ∧ ∀ call, (d.machine call).Storage d.scope := by
  obtain ⟨_,h⟩ := numbering (items.flatMap item)
  obtain ⟨closed,known⟩ := program shape h
  exact ⟨_,known,fun call => Table.storage _ closed call⟩

end InvarGenT.Progress.Inventory
