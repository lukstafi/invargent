import JCA.Words.System

namespace JCA.Words.Normalize
open Gate
variable {A X : Type}

/-- The name at position i denotes the suffix starting at i. The last
    position names the empty word. -/
def suffix (i : Nat) : Expr A X → List (Gate A (X ⊕ Nat))
  | [] => [.unit (.inr i)]
  | .inl a :: e => .letter a (.inr (i+1)) (.inr i) :: suffix (i+1) e
  | .inr x :: e => .product (.inl x) (.inr (i+1)) (.inr i) :: suffix (i+1) e

@[simp] theorem length_suffix (i : Nat) (e : Expr A X) :
    (suffix i e).length = e.length + 1 := by
  induction e generalizing i with
  | nil => rfl
  | cons a e ih => cases a <;> simp [suffix,ih]

theorem read {τ : X ⊕ Nat → List A} {i : Nat} {e : Expr A X} (h : All τ (suffix i e)) :
    τ (.inr i) = eval (fun x => τ (.inl x)) e := by
  induction e generalizing i with
  | nil => exact h _ (.head _)
  | cons a e ih =>
    cases a <;> simp only [suffix,all_cons,Holds] at h <;>
      rw [← h.1,ih h.2] <;> rfl

def values (σ : X → List A) : Expr A X → List (List A)
  | [] => [[]]
  | a :: e => eval σ (a :: e) :: values σ e

@[simp] theorem length_values (σ : X → List A) (e : Expr A X) :
    (values σ e).length = e.length + 1 := by
  induction e <;> simp_all [values]

def assigned (σ : X → List A) (ws : List (List A)) : X ⊕ Nat → List A :=
  Sum.elim σ fun i => ws[i]?.getD []

theorem lookup (σ : X → List A) (pre post : List (List A)) (e : Expr A X) :
    assigned σ (pre ++ (values σ e ++ post)) (.inr pre.length) = eval σ e := by
  change ((pre ++ (values σ e ++ post))[pre.length]?).getD [] = _
  rw [List.getElem?_append_right (by omega),Nat.sub_self]
  cases e <;> rfl

theorem write (σ : X → List A) (pre post : List (List A)) (e : Expr A X) :
    All (assigned σ (pre ++ (values σ e ++ post))) (suffix pre.length e) := by
  induction e generalizing pre with
  | nil =>
    simp only [suffix,All,List.forall_mem_singleton,Holds]
    exact lookup σ pre post []
  | cons a e ih =>
    have first := lookup σ pre post (a::e)
    have next := lookup σ (pre ++ [eval σ (a::e)]) post e
    have tail := ih (pre ++ [eval σ (a::e)])
    simp only [values,List.append_assoc,List.cons_append,List.nil_append,
      List.length_append,List.length_singleton] at first next tail ⊢
    cases a <;> simp only [suffix,all_cons,Holds] <;>
      exact ⟨by rw [first,next]; rfl,tail⟩

end JCA.Words.Normalize
