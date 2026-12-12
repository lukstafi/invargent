import InvarGenT.Progress.Behavior

namespace InvarGenT.Progress
open Runtime Inventory Formula

namespace Coverage

def included (P : Coverage) : Entry → Prop
  | .block _ => True
  | .fn e => P.total e

variable {P : Coverage}

theorem pattern_included (p : Pat) : ∀ x ∈ pattern p, P.included x := by
  induction p with
  | bind | wild => simp [pattern]
  | both _ _ i j => rw [pattern,List.forall_mem_append]; exact ⟨i,j⟩
  | ctor _ _ i => rw [pattern,List.forall_mem_cons,each_iff]; exact ⟨trivial,i⟩

theorem expr_included {e} (h : P.total e) : ∀ x ∈ expr e, P.included x := by
  induction e with
  | var | lit | reject => simp [expr]
  | add _ _ l r | app _ _ l r =>
    rw [expr,List.forall_mem_append]
    exact ⟨l h.1,r h.2⟩
  | scale _ _ ih => exact ih h
  | ctor _ _ ih =>
    rw [expr,List.forall_mem_cons,each_iff]
    exact ⟨trivial,fun i => ih i (h i)⟩
  | abs p m l r e il ir ie =>
    simp only [expr,List.forall_mem_cons,each_iff,List.forall_mem_append]
    refine ⟨h,fun i => ?_⟩
    obtain ⟨a,b,c⟩ := h.2 i
    exact ⟨⟨⟨pattern_included _,fun j => il i j (a j)⟩,fun j => ir i j (b j)⟩,ie i c⟩
  | assertLe _ _ _ l r b | assertEq _ _ _ l r b =>
    simp only [expr,List.forall_mem_append]
    exact ⟨⟨l h.1,r h.2.1⟩,b h.2.2⟩
  | letIn _ _ _ l r =>
    simp only [expr,List.forall_mem_append]
    exact ⟨⟨pattern_included _,l h.2.1⟩,r h.2.2⟩
  | letRec _ _ _ _ l r =>
    rw [expr,List.forall_mem_append]
    exact ⟨l h.1,r h.2⟩

theorem item_included {i} (h : P.item i) : ∀ x ∈ Inventory.item i, P.included x := by
  cases i with
  | prim => simp [Inventory.item]
  | define =>
    rw [Inventory.item,List.forall_mem_append]
    exact ⟨pattern_included _,expr_included h.1⟩
  | recursive =>
    rw [Inventory.item,List.forall_mem_append,List.forall_mem_flatMap]
    exact ⟨expr_included h.1,fun e he => expr_included (h.2 e he)⟩

theorem closures {items} (ok : P.program items) (idx : Entry → Nat)
    {v ρ e} (eq : (table (items.flatMap Inventory.item) idx).heap v = .closure ρ e) :
    P.total e := by
  unfold Table.heap at eq
  split at eq <;> try contradiction
  all_goals split at eq <;> try contradiction
  rename_i decoded
  cases eq
  simp only [table] at decoded
  split at decoded
  · rename_i found
    cases decoded
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp (List.mem_of_getElem? found)
    exact item_included (ok i hi) _ mem
  · contradiction

end Coverage

/-- Closed-program progress with a syntactic restriction on recursive
    allocation, an accepted checker trace and a separate coverage proof.
    Neither the heap nor a dynamic reachability property is an input. -/
theorem complete_program {check : Prop → Formula → Prop} (trust : Reliable check)
    {items : List Item} {declared : Ctor → Prop} {facts : Nat → Invariant} {r : Nat}
    (rounds : Rounds (Rule declared) facts)
    (includes : ∀ k, Entry.block k ∈ items.flatMap item → declared k)
    (locals : ∀ i ∈ items, localItem i) (shape : any.program items)
    (ok : Checked check (facts r) empty items)
    (total : Coverage.program ⟨declared,facts r⟩ items) :
    ∃ t : Table, t.Closed ∧
      (let M := t.machine noCalls
       (∀ d, M.LoadProgress blank (facts r) noExternals empty blank items d) ∧
       (M.Completes blank (facts r) noExternals empty blank items ∨ M.Diverges blank blank items)) := by
  obtain ⟨idx,num⟩ := numbering (items.flatMap item)
  obtain ⟨cl,known⟩ := Inventory.program shape num
  let t := table (items.flatMap item) idx
  let M := t.machine noCalls
  have mem := Table.storage t cl noCalls
  have covered : Covered M.heap declared :=
    fun v k fields eq => includes k (table_member (mem.known v k fields eq))
  have svc : M.Services .single (facts r) noExternals :=
    ⟨accurate_round covered rounds r,fun _ _ _ _ _ bad => bad.elim,fun _ _ _ _ bad => bad.elim⟩
  have valid : Coverage.Valid ⟨declared,facts r⟩ (Has (facts r) noExternals M.heap) M.heap :=
    ⟨covered,svc.accurate,fun _ _ _ => Coverage.closures total idx⟩
  have supplied : ∀ i ∈ items, Supplies (facts r) noExternals M.heap blank i := by
    intro i m
    have hi := locals i m
    cases i with
    | prim => exact False.elim hi
    | _ => trivial
  have env : Models (Has (facts r) noExternals M.heap) blank empty := fun _ _ h => h.elim
  have typed := checked_programs_are_typable trust ok
  exact ⟨t,cl,Machine.load_total mem svc valid known typed supplied env total,
    Machine.total_behavior mem svc valid known typed supplied env total⟩

end InvarGenT.Progress
