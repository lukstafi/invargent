import JCA.Monadic.Terms

namespace JCA.Monadic
variable {A C H : Type}

/-- Binding a variable leaf to a suffix and the opposite leaf.
    The suffix may be empty when the two prefixes are identical. -/
def CanBind (a b : Term A C H) :=
  (∃ x, a.leaf = .inr x) ∧ ∃ u, b.word = a.word ++ u

theorem align {a b : Term A C H} {θ} (ok : a.value θ = b.value θ)
    (diff : a.leaf ≠ b.leaf) : CanBind a b ∨ CanBind b a := by
  have forward (l r : Term A C H) (eq : l.value θ = r.value θ)
      (ne : l.leaf ≠ r.leaf) (u : List A) (tail : r.word = l.word ++ u) :
      CanBind l r ∨ CanBind r l := by
    cases h : l.leaf with
    | inr x => exact .inl ⟨⟨x,h⟩,u,tail⟩
    | inl c =>
      unfold Term.value at eq
      rw [tail,add_add,add_cancel,h] at eq
      have nil : u = [] := by
        have first := congrArg Prod.fst eq.symm
        exact (List.append_eq_nil_iff.mp first).1
      subst u
      rw [List.append_nil] at tail
      cases k : r.leaf with
      | inr y => exact .inr ⟨⟨y,k⟩,[],by simp [tail]⟩
      | inl d =>
        rw [k,add_empty] at eq
        have same := congrArg Prod.snd eq
        exact (ne (h.trans ((congrArg Sum.inl (show c = d from same)).trans k.symm))).elim
  have first := congrArg Prod.fst ok
  rcases List.append_eq_append_iff.mp first with ⟨u,h,_⟩|⟨u,h,_⟩
  · exact forward a b ok diff u h
  · exact (forward b a ok.symm (Ne.symm diff) u h).symm

theorem binding_iff {a b : Term A C H} {x : H} (hx : a.leaf = .inr x)
    {u : List A} (tail : b.word = a.word ++ u) (θ) :
    a.value θ = b.value θ ↔ θ x = add u (read θ b.leaf) := by
  rw [Term.value,Term.value,hx,tail,add_add,add_cancel]
  rfl

variable [DecidableEq H]

def Term.bind (x : H) (u : List A) (e : Leaf C H) (t : Term A C H) : Term A C H :=
  match t.leaf with
  | .inr y => if y = x then ⟨t.word ++ u,e⟩ else t
  | .inl _ => t

def bound (x : H) (u : List A) (e : Leaf C H) (es : Rows A C H) : Rows A C H :=
  es.map fun p => (p.1.bind x u e,p.2.bind x u e)

def extend (θ : H → Ground A C) (x : H) (u : List A) (e : Leaf C H) :=
  Term.set θ x (add u (read θ e))

theorem Term.value_bind (x : H) (u : List A) (e : Leaf C H) (θ) (t : Term A C H) :
    (t.bind x u e).value θ = t.value (extend θ x u e) := by
  obtain ⟨w,c|y⟩ := t
  · rfl
  · by_cases h : y = x <;> simp [bind,h,value,read,extend,set]

theorem bound_iff (x : H) (u : List A) (e : Leaf C H) (θ) (es : Rows A C H) :
    holds (bound x u e es) θ ↔ holds es (extend θ x u e) := by
  simp only [bound,holds,List.forall_mem_map,Term.value_bind]

theorem extend_iff {e : Leaf C H} {x : H} (miss : e ≠ .inr x) (u : List A)
    (θ : H → Ground A C) :
    (∃ ρ, extend ρ x u e = θ) ↔ θ x = add u (read θ e) := by
  constructor
  · rintro ⟨ρ,rfl⟩
    unfold extend
    rw [Term.read_set miss]
    simp [Term.set]
  · intro h
    refine ⟨θ,?_⟩
    funext y
    by_cases eq : y = x <;> simp [extend,Term.set,eq,← h]

end JCA.Monadic
