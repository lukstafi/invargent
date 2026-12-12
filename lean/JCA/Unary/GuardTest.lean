import JCA.Unary.Selectors

namespace JCA.Unary.Guarded
open CNF Words.ThreeSAT Binary
variable {A X B : Type}

/-- Add the negated selector to both implications defining equality. -/
def equalIf {V : Type} (l : Literal V) (x y : V) : Formula V :=
  [((l.1,!l.2),(x,false),(y,true)),((l.1,!l.2),(x,true),(y,false))]

theorem equalIf_iff {V : Type} (u : V → Bool) (l : Literal V) (x y : V) :
    Models u (equalIf l x y) ↔ (u l.1 = l.2 → u x = u y) := by
  obtain ⟨z,b⟩ := l
  cases b <;> cases h : u z <;> cases p : u x <;> cases q : u y <;>
    simp [Models,equalIf,SatAt,TrueAt,h,p,q]

/-- Adders run on both sides. Only the comparison is conditional. -/
def testIf (W : Nat) (l : Literal (Node A X B)) (p : Expr A X × Expr A X) :=
  ((emitWord W p.1 ++ emitWord W p.2).map (rename Node.arith)) ++
    perBit W (fun i => equalIf l (.arith (sumBit p.1 i)) (.arith (sumBit p.2 i)))

theorem testIf_iff (u : Node A X B → Bool) (W : Nat) (l p) :
    Models u (testIf W l p) ↔
      (Models (values u) (emitWord W p.1) ∧ Models (values u) (emitWord W p.2)) ∧
      ∀ i, i < W → u l.1 = l.2 → values u (sumBit p.1 i) = values u (sumBit p.2 i) := by
  simp only [testIf,combined,renamed,indexed,equalIf_iff]
  rfl

theorem testIf_sound {u : Node A X B → Bool} {W : Nat} {l p}
    (literals : ∀ b, values u (.fixed b) = b) (pos : 0 < W)
    (h : Models u (testIf W l p)) (enabled : u l.1 = l.2) :
    length (recover W (values u)) p.1 = length (recover W (values u)) p.2 := by
  obtain ⟨⟨left,right⟩,eq⟩ := (testIf_iff ..).mp h
  rw [← emit_sound literals pos left,← emit_sound literals pos right]
  exact (read_iff _ _ _).mpr (fun i hi => eq i hi enabled)

theorem testIf_complete {n : Nat} {v : B → Bool} {k : X → Nat}
    {l : Literal (Node A X B)} {p : Expr A X × Expr A X}
    (fits : ∀ x, k x < 2 ^ n) (small : p.1.length + p.2.length ≤ n)
    (h : extend v k l.1 = l.2 → length k p.1 = length k p.2) :
    Models (extend v k) (testIf (width n) l p) := by
  obtain ⟨left,hl⟩ := model_word fits (w := p.1) (by omega)
  obtain ⟨right,hr⟩ := model_word fits (w := p.2) (by omega)
  apply (testIf_iff ..).mpr
  refine ⟨⟨hl,hr⟩,fun i hi yes => ?_⟩
  change model k (sumBit p.1 i) = model k (sumBit p.2 i)
  rw [model_sum,model_sum]
  exact (read_iff _ _ _).mp (left.trans ((h yes).trans right.symm)) i hi

theorem testIf_size (W : Nat) (l : Literal (Node A X B)) (p) :
    (testIf W l p).length = (20 * W + 2) * (p.1.length + p.2.length) + 2 * W := by
  rw [testIf,List.length_append,List.length_map,List.length_append,emit_size,emit_size,
    perBit_size W _ (size := 2) (by intro; rfl),Nat.mul_add (20 * W + 2)]

end JCA.Unary.Guarded
