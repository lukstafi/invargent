import Std

namespace JCA.Monadic

/-- Unary letters form a word. A ground tree ends in a constant. -/
abbrev Ground (A C : Type) := List A × C
abbrev Leaf (C H : Type) := C ⊕ H

structure Term (A C H : Type) where
  word : List A
  leaf : Leaf C H

abbrev Rows (A C H : Type) := List (Term A C H × Term A C H)

variable {A C H : Type}

def read (θ : H → Ground A C) : Leaf C H → Ground A C
  | .inl c => ([],c)
  | .inr x => θ x

def add (w : List A) (t : Ground A C) : Ground A C := (w ++ t.1,t.2)

@[simp] theorem add_empty (t : Ground A C) : add [] t = t := rfl
@[simp] theorem add_add (w v : List A) (t : Ground A C) :
    add (w ++ v) t = add w (add v t) := by simp [add]

theorem add_cancel {w : List A} {x y : Ground A C} :
    add w x = add w y ↔ x = y := by simp [add,Prod.ext_iff]

theorem same_end {w v : List A} {x : Ground A C} :
    add w x = add v x ↔ w = v := by simp [add]

namespace Term

def value (θ : H → Ground A C) (t : Term A C H) := add t.word (read θ t.leaf)

variable [DecidableEq H]

def set (θ : H → Ground A C) (x : H) (v : Ground A C) :=
  fun y => if y = x then v else θ y

theorem read_set {x : H} {e : Leaf C H} (miss : e ≠ .inr x) (θ : H → Ground A C) (v) :
    read (set θ x v) e = read θ e := by
  cases e <;> simp_all [read,set]

theorem unique (base other : Ground A C) (diff : base ≠ other) {a b : Term A C H} :
    (∀ θ, a.value θ = b.value θ) ↔ a = b := by
  have fixed (u v : Term A C H) (x : H) (hx : u.leaf = .inr x)
      (eq : ∀ θ, u.value θ = v.value θ) : v.leaf = .inr x := by
    apply Classical.byContradiction
    intro miss
    have one (g) := eq (set (fun _ => base) x g)
    simp only [value,hx,read_set miss] at one
    have same := add_cancel.mp ((one base).trans (one other).symm)
    exact diff (by simpa [read,set] using same)
  constructor
  · intro eq
    have leaf : a.leaf = b.leaf := by
      cases l : a.leaf with
      | inr x => exact (fixed a b x l eq).symm
      | inl c =>
        cases r : b.leaf with
        | inr x => exact l.symm.trans (fixed b a x r (fun θ => (eq θ).symm))
        | inl d =>
          have same := congrArg Prod.snd (eq (fun _ => base))
          simpa [value,add,read,l,r] using same
    have front := eq (fun _ => base)
    rw [value,value,leaf] at front
    have := same_end.mp front
    cases a; cases b
    simp_all
  · rintro rfl θ; rfl

end Term

def holds (es : Rows A C H) (θ : H → Ground A C) :=
  ∀ p ∈ es, p.1.value θ = p.2.value θ

def Valid (d c : Rows A C H) :=
  (∃ θ, holds d θ) ∧ ∀ θ, holds d θ → holds c θ

theorem cons_iff {l r : Term A C H} {es θ} :
    holds ((l,r)::es) θ ↔ l.value θ = r.value θ ∧ holds es θ :=
  List.forall_mem_cons

end JCA.Monadic
