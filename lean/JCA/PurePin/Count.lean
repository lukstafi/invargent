import JCA.PurePin.Criterion

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

def Spans (E : Edges Nat) (b : Nat) (ts : List Nat) :=
  ∀ p : Nat → Bool, Equal E p → ∀ t ∈ ts, p t = p b

namespace Spans
variable {E : Edges Nat} {b x : Nat} {ts ss : List Nat}

theorem incident (ok : Spans E b ts) (mem : x ∈ ts) (ne : x ≠ b) :
    ∃ e ∈ E, e.1 = x ∨ e.2 = x := by
  apply Classical.byContradiction
  intro miss
  have hit : Equal E (fun i => decide (i = x)) := by
    intro e me
    have l : e.1 ≠ x := fun h => miss ⟨_,me,.inl h⟩
    have r : e.2 ≠ x := fun h => miss ⟨_,me,.inr h⟩
    simp [l,r]
  have := ok _ hit x mem
  simp [Ne.symm ne] at this

theorem collapse (ok : Spans E b ts) {e : Nat × Nat} (m : e ∈ E)
    (adj : e.1 = x ∨ e.2 = x) (ne : x ≠ b)
    (part : ∀ y ∈ ss, y ∈ ts ∧ y ≠ x) :
    ∃ F : Edges Nat, F.length + 1 = E.length ∧ Spans F b ss := by
  let other := if e.1 = x then e.2 else e.1
  let f := fun y => if y = x then other else y
  have eq : f e.1 = f e.2 := by
    unfold f other
    by_cases a : e.1 = x
    · simp [a]
    · simp [a,adj.resolve_left a]
  let F := (E.erase e).map fun a => (f a.1,f a.2)
  refine ⟨F,?_,?_⟩
  · rw [List.length_map,List.length_erase_of_mem m]
    have := List.length_pos_of_mem m
    omega
  intro p stable y my
  have ext : Equal E (p ∘ f) := by
    intro a ma
    by_cases h : a = e
    · subst a
      exact congrArg p eq
    · exact (equal_map _ _ _).mp stable a ((List.mem_erase_of_ne h).mpr ma)
  obtain ⟨my',n⟩ := part y my
  simpa only [Function.comp_apply,f,if_neg n,if_neg (Ne.symm ne)] using ok _ ext y my'

theorem count (ok : Spans E b ts) (nd : ts.Nodup) (absent : b ∉ ts) :
    ts.length ≤ E.length := by
  induction ts generalizing E with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have ne : x ≠ b := fun eq => absent (eq ▸ List.Mem.head _)
    obtain ⟨e,mem,adj⟩ := ok.incident (.head _) ne
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨F,len,span⟩ := ok.collapse (ss := xs) mem adj ne
      (fun y my => ⟨.tail _ my,fun eq => no (eq ▸ my)⟩)
    rw [List.length_cons,← len]
    exact Nat.succ_le_succ (ih span tail (fun m => absent (.tail _ m)))

theorem tight (ok : Spans E b ts) (nd : ts.Nodup) (absent : b ∉ ts)
    (len : E.length ≤ ts.length) {e} (m : e ∈ E) :
    (e.1 = b ∨ e.1 ∈ ts) ∧ (e.2 = b ∨ e.2 ∈ ts) := by
  have hit {x} (adj : e.1 = x ∨ e.2 = x) : x = b ∨ x ∈ ts := by
    by_cases ne : x = b
    · exact Or.inl ne
    apply Or.inr
    apply Classical.byContradiction
    intro no
    obtain ⟨F,short,span⟩ := ok.collapse (ss := ts) m adj ne
      (fun y my => ⟨my,fun eq => no (eq ▸ my)⟩)
    have := span.count nd absent
    omega
  exact ⟨hit (.inl rfl),hit (.inr rfl)⟩

end Spans

end JCA.PurePin
