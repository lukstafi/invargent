import JCA.Colouring.TwoProof
import JCA.Colouring.Controls

namespace JCA.Colouring.Two
open Pattern
variable {S X Y : Type} {rank : S → Nat} {k n m : Nat} (K : Kit rank) (T : Family k)

theorem rename_size (f : X → Y) (p : Pattern rank X) :
    size (p.sub (fun i => hole (f i))) = size p := by
  induction p with
  | hole => rfl
  | node g args ih => simp only [sub,size,ih]

/-- Count the children of every nonleaf. This additive cost is the
    number of nodes minus one for every tree, including its padding. -/
def cost (p : Pattern rank X) := size p - 1

theorem counted (p : Pattern rank X) : size p = cost p + 1 := by
  unfold cost
  cases p <;> simp [size]

@[simp] theorem cost_hole (i : X) : cost (hole i : Pattern rank X) = 0 := rfl

@[simp] theorem cost_pair (p q : Pattern rank X) :
    cost (K.pair p q) = cost p + cost q + rank K.f := by
  have h := K.pair_size p q
  rw [counted,counted p,counted q] at h
  omega

@[simp] theorem cost_atom : cost (lift K.atom : Pattern rank X) = 0 := by
  simp [cost]

@[simp] theorem cost_two : cost (lift K.two : Pattern rank X) = rank K.f := by
  simp [cost,Kit.two_size]; omega

theorem written_d :
    written (D K k n) = 2 + 20 * rank K.f := by
  simp only [D,template,written,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Nat.add_zero,Eqn.map,rename_size]
  simp only [counted,blankTerm,blockTerm,write,row,cellTerm,cost_hole,cost_pair,cost_atom,cost_two]
  omega

theorem rhs_size (e : Fin T.length) : size (rhs K T e) = 1 + 15 * rank K.f := by
  rw [counted]
  simp only [rhs,write,row,cellTerm,cost_pair,cost_hole,cost_two]
  omega

theorem written_c :
    written (C K T) = 2 + T.length * (17*rank K.f) := by
  simp only [C,written,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [K.repeated _ _ 0 (fun _ => rfl), K.repeated _ _ _ (rhs_size K T), length_indices]
  rw [show 17 * rank K.f = (0 + rank K.f) + (15 * rank K.f + rank K.f) by omega]
  rw [Nat.mul_add T.length (0 + rank K.f)]; omega

theorem total_size :
    total (k + T.length + T.length + 3) (D K k T.length) (C K T) =
      k + 2*T.length + 9 + 20*rank K.f + T.length*(17*rank K.f) := by
  rw [total,written_d,written_c,(shape K T).1,(shape K T).2]
  omega

theorem size_exact (G : Graph n m) :
    let tests := Triples.tests G
    total (3*n + 3*m + tests.length + tests.length + 3)
      (D K (3*n + 3*m) tests.length) (C K tests) =
        5*n + 9*m + 9 + 20*rank K.f + (n+3*m)*(17*rank K.f) := by
  dsimp only
  rw [total_size,Triples.count]
  omega

theorem controls :
    Answer K (Triples.tests Controls.triangle) ∧
    ¬ Answer K (Triples.tests Controls.clique) := by
  rw [reduction,reduction]
  exact ⟨⟨id,arc_diff⟩,Controls.four⟩

example : ¬ Answer Controls.ternary (Triples.tests Controls.clique) :=
  (controls _).2

end JCA.Colouring.Two
