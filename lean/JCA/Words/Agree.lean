import JCA.Words.Number
import JCA.Words.Support

namespace JCA.Words.Normalize
open Gate
variable {A X : Type} {σ τ : X ⊕ Nat → List A}

def Same (σ τ : X ⊕ Nat → List A) (gs : List (Gate A (X ⊕ Nat))) :=
  ∀ x ∈ support gs, σ x = τ x

theorem same_cons (g : Gate A (X ⊕ Nat)) (gs : List (Gate A (X ⊕ Nat))) :
    Same σ τ (g::gs) ↔ (∀ x ∈ g.names, σ x = τ x) ∧ Same σ τ gs := by
  simp only [Same,support,List.flatMap_cons,List.forall_mem_append]

theorem same_append (gs hs : List (Gate A (X ⊕ Nat))) :
    Same σ τ (gs ++ hs) ↔ Same σ τ gs ∧ Same σ τ hs := by
  simp only [Same,support,List.flatMap_append,List.forall_mem_append]

theorem suffix_head (i : Nat) (e : Expr A X) (h : Same σ τ (suffix i e)) :
    σ (.inr i) = τ (.inr i) := by
  cases e with
  | nil => exact h _ (.head _)
  | cons a e =>
    cases a <;> simp [suffix,same_cons,names] at h
    · exact h.1.2
    · exact h.1.2.2

theorem suffix_iff {i : Nat} {e : Expr A X}
    (l : All σ (suffix i e)) (r : All τ (suffix i e)) :
    Same σ τ (suffix i e) ↔ ∀ x ∈ e.filterMap Sum.getRight?, σ (.inl x) = τ (.inl x) := by
  induction e generalizing i with
  | nil =>
    have eq := (read l).trans (read r).symm
    simp [Same,support,suffix,names,eq]
  | cons a e ih =>
    cases a with
    | inl a =>
      simp only [suffix,all_cons,Holds] at l r
      have tail := ih l.2 r.2
      simp [-List.mem_filterMap,suffix,same_cons,names,Sum.getRight?]
      exact ⟨fun h => tail.mp h.2, fun h => by
        have s := tail.mpr h
        have eq := suffix_head _ _ s
        exact ⟨⟨eq,l.1.symm.trans ((congrArg (a :: ·) eq).trans r.1)⟩,s⟩⟩
    | inr x =>
      simp only [suffix,all_cons,Holds] at l r
      have tail := ih l.2 r.2
      simp [-List.mem_filterMap,suffix,same_cons,names,Sum.getRight?,List.forall_mem_cons]
      refine ⟨fun h => ⟨h.1.1,tail.mp h.2⟩,?_⟩
      rintro ⟨first,rest⟩
      have s := tail.mpr rest
      have eq := suffix_head _ _ s
      exact ⟨⟨first,eq,by rw [← l.1,← r.1,first,eq]⟩,s⟩

/-- The fresh suffix names have no independent choices. -/
theorem emit_iff {i : Nat} {es : System A X}
    (l : All σ (emit i es)) (r : All τ (emit i es)) :
    Same σ τ (emit i es) ↔ ∀ x ∈ pool es, σ (.inl x) = τ (.inl x) := by
  induction es generalizing i with
  | nil => simp [emit,Same,support,pool]
  | cons eq es ih =>
    obtain ⟨e,f⟩ := eq
    simp only [emit,all_cons,all_append] at l r
    have left := suffix_iff l.2.1.1 r.2.1.1
    have right := suffix_iff l.2.1.2 r.2.1.2
    have tail := ih l.2.2 r.2.2
    simp only [emit,same_cons,same_append,names,List.forall_mem_cons,List.forall_mem_singleton,
      pool,List.flatMap_cons,List.filterMap_append,List.forall_mem_append] at tail ⊢
    rw [← left,← right,← tail]
    exact ⟨And.right,fun h => ⟨⟨suffix_head _ _ h.1.1,suffix_head _ _ h.1.2,by simp⟩,h⟩⟩

def valuesOn (es : System A X) (v : X → List A) :=
  assigned v (fill v es)

theorem all_values {es : System A X} {v : X → List A} (ok : Satisfies v es) :
    All (valuesOn es v) (emit 0 es) := extend ok []

theorem same_restrict {gs : List (Gate A (X ⊕ Nat))} :
    restrict gs σ = restrict gs τ ↔ Same σ τ gs :=
  ⟨fun eq x h => congrFun eq ⟨x,h⟩,fun h => funext fun x => h x.val x.property⟩

end JCA.Words.Normalize
