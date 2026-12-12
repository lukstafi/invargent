import JCA.Repeated.Affine

namespace JCA.Repeated
open Binary Branching History Size LinearExamples

namespace Size
variable {A Q V : Type} [DecidableEq A] [DecidableEq Q] [DecidableEq V]
  (letters : Cover (Label A (Machine.Visible Q) V))
  (rs : Table (Label A (Machine.Visible Q) V))

def increment :=
  charge letters rs +
    cost letters rs (literal (T.atom (Label.out Machine.Visible.tick)))

theorem increment_pos : 0 < increment letters rs :=
  Nat.lt_of_lt_of_le (positive _ _ _) (Nat.le_add_right _ _)

theorem grows (q : Q) (n m : Nat) :
    cost letters rs (Diagram.first (Machine.showConfig ⟨q,n+1,m⟩)) =
      cost letters rs (Diagram.first (Machine.showConfig ⟨q,n,m⟩)) + increment letters rs := by
  simp only [Diagram.first,Diagram.bundle,Machine.showConfig,Machine.tally,
    T.map_pair,T.map_atom,literal,binary_cost,increment,Nat.add_assoc]
  omega

end Size

namespace Machine
variable {Q : Type} [DecidableEq Q] {S : Type} {r : S → Nat}
  (M : Machine Q) (qs : Cover Q) (P : Padding r)

theorem linear (q : Q) (m : Nat) :
    ((M.template qs P).onInput (fun n => ⟨q,n,m⟩)).Affine := by
  let letters := History.letters (glyphs _) (visible qs) (states M.code.length)
      (A := M.G)
  let rs := M.diagram.table (glyphs _) (states _)
  exact affine P (M.source qs) M.start M.goal (fun n => ⟨q,n,m⟩) (increment letters rs)
    (increment_pos _ _) (fun n => grows letters rs q n m)

end Machine

namespace Program

variable {Q : Type} [DecidableEq Q] {S : Type} {r : S → Nat}
  (F : Program Q) (qs : Cover Q) (P : Padding r)

theorem linear : (F.family qs P).Affine :=
  (F.compile qs).linear (History.alphabet qs) P (some F.entry) 0

include qs P in
/-- The only changing equation has a positive affine written size as
    a function of the unary input. No sharing of subtrees is assumed. -/
theorem lower :
    ∃ p, ∃ T : Template Nat r p, T.Affine ∧ ∀ n,
      (Prefix (U 6 p) T.premise (T.conclusion n) [T.exampleTree] ↔ F.Accepts n) ∧
        T.Shape n ∧ T.Split n :=
  ⟨_,F.family qs P,F.linear qs P,fun n => ⟨F.reduction qs P n,F.shape qs P n,F.split qs P n⟩⟩

end Program
end JCA.Repeated
