import JCA.Unary.Equivalence
import JCA.Words.GuardSyntax

namespace JCA.Unary.Guarded
variable {A X B : Type}

abbrev GuardList (A X B : Type) := List (Words.Guard A X B)

def total (gs : GuardList A X B) (es : System A X) :=
  Words.guardSymbols gs + Words.Normalize.symbols es

theorem total_cons (g : Words.Guard A X B) (gs : GuardList A X B) (es : System A X) :
    total (g :: gs) es = (g.lhs.length + g.rhs.length) + total gs es := by
  simp [total,Words.guardSymbols,Nat.add_assoc]

/-- Keep exactly the rows selected by v, together with all unconditional rows. -/
def select (v : B → Bool) : GuardList A X B → System A X → System A X
  | [], es => es
  | g :: gs, es =>
    let tail := select v gs es
    if v g.cond.1 = g.cond.2 then (g.lhs,g.rhs) :: tail else tail

theorem selected (v : B → Bool) (gs : GuardList A X B) (es : System A X)
    (P : Expr A X × Expr A X → Prop) :
    (∀ p ∈ select v gs es, P p) ↔
      (∀ g ∈ gs, v g.cond.1 = g.cond.2 → P (g.lhs,g.rhs)) ∧ ∀ p ∈ es, P p := by
  induction gs with
  | nil => simp [select]
  | cons g gs ih =>
    by_cases h : v g.cond.1 = g.cond.2 <;>
      simp only [select,h,if_true,if_false,List.forall_mem_cons,ih,and_assoc,
        true_implies,false_implies,true_and]

theorem guarded_iff (σ : X → List A) (v : B → Bool)
    (cs : Words.CNF B) (gs : GuardList A X B) (es : System A X) :
    Words.Guarded σ v cs gs es ↔ Words.Allowed v cs ∧ Solves (select v gs es) σ :=
  and_congr_right fun _ => (selected v gs es (fun p => expand σ p.1 = expand σ p.2)).symm

theorem selected_size (v : B → Bool) (gs : GuardList A X B) (es : System A X) :
    (symbols (select v gs es)).length ≤ total gs es := by
  induction gs with
  | nil =>
    rw [select,total,show Words.guardSymbols ([] : GuardList A X B) = 0 from rfl,Nat.zero_add]
    induction es with
    | nil => exact Nat.le_refl _
    | cons p es ih =>
      simp only [symbols,List.flatMap_cons,List.length_append,Words.Normalize.symbols,
        List.map_cons,List.sum_cons] at ih ⊢
      omega
  | cons g gs ih =>
    rw [total_cons]
    unfold select
    split
    · simp only [symbols,List.flatMap_cons,List.length_append] at ih ⊢
      omega
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

theorem guards_fit {gs : GuardList A X B} {g} (m : g ∈ gs) (es : System A X) :
    g.lhs.length + g.rhs.length ≤ total gs es := by
  induction gs with
  | nil => contradiction
  | cons q gs ih =>
    rw [total_cons]
    rcases List.mem_cons.mp m with rfl | h
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

theorem equations_fit {es : System A X} {p} (m : p ∈ es) (gs : GuardList A X B) :
    p.1.length + p.2.length ≤ total gs es := by
  have lim := selected_size (fun _ => false) ([] : GuardList A X B) es
  exact Nat.le_trans (CNF.side_lengths m) (Nat.le_trans lim (by
    simp [total,Words.guardSymbols]))

theorem small {cs : Words.CNF B} {gs : GuardList A X B} {es : System A X}
    {σ : X → List A} {v : B → Bool} (h : Words.Guarded σ v cs gs es) :
    ∃ l, Balanced (select v gs es) l ∧ ∀ x, l x < 2 ^ total gs es := by
  obtain ⟨l,ok,fits⟩ := (Small.bounded_iff _).mp ⟨_,balanced ((guarded_iff ..).mp h).2⟩
  exact ⟨l,ok,fun x => Nat.lt_of_lt_of_le (fits x)
    (Nat.pow_le_pow_right Nat.zero_lt_two (selected_size _ _ _))⟩

end JCA.Unary.Guarded
