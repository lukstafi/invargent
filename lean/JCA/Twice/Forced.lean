import JCA.Twice.Size
import JCA.Offsets.Lower

namespace JCA.Twice.Table
open Words PairWords Certificate
variable {A S B : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (t : Table A m k) (ne : s.g ≠ b)

include ne in
theorem encoded {θ w} (read : Read s b (witness s b f t θ) w) :
    (∀ j, w (base k (t.x j)) ++ w (base k (t.y j)) = w (base k (t.z j))) ∧
    ∀ i a, t.literal i = some a → w (base k i) = Code.encode s b f a := by
  have p := protocol s b f t θ
  constructor
  · intro j
    have e := arithmetic p read ne j
    simpa [transfer p read ne j 0 (by decide),transfer p read ne j 1 (by decide),
      transfer p read ne j 2 (by decide),home,gates,source,left,right,result] using e
  · intro i a mark
    obtain ⟨l,_,eq⟩ := base_menu s b p read i (Twice.port _)
    rw [literal_at s b f t θ i mark] at eq
    have same := PairWords.unique s b ne (x := .link (base k i) (extent m k)) eq
    subst l
    exact (right_cancel _ eq).symm

abbrev Answer (E : Constraint rank (Wire (extent m k) ⊕ B)) :=
  Answers (fun _ : Unit => meet rank _) (fun _ => pins s b _) (projects E) ∧
  ∃ v, projects E v ∧ inst (pattern s b f t) v

include ne in
theorem lower (mono : Monadic.Mono rank)
    {E : Constraint rank (Wire (extent m k) ⊕ B)} {nodes}
    (closed : Closed nodes) (written : Contains nodes E)
    (ok : Answer s b f t E) :
    ∃ u : Fin m → Word rank,
      (∀ j, u (t.x j) ++ u (t.y j) = u (t.z j)) ∧
      (∀ i a, t.literal i = some a → u i = Code.encode s b f a) ∧
      ∀ i, (u i).length + i.val + 3 ≤ (nodes.filter built).length := by
  obtain ⟨h,v,sat,instP⟩ := ok
  obtain ⟨w,read,forced⟩ := observe s b ne mono h sat (changes s b ne f t v instP)
  obtain ⟨θ,ev⟩ := instP
  have eq : v = witness s b f t θ := funext ev
  subst v
  obtain ⟨products,constants⟩ := encoded s b f t ne read
  refine ⟨fun i => w (base k i),products,constants,fun i => ?_⟩
  obtain ⟨x,hx⟩ := forced (base k i)
  have depth := projected_depth (Tandem.alphabet s) closed written ⟨_,sat⟩ hx
  have size := Nat.le_trans (Offsets.nodes_le mono _) depth
  rw [Tandem.Growth.nodes,PairRun.low_nodes] at size
  simp only [base,Fin.coe_castAdd] at size ⊢
  omega

end JCA.Twice.Table
