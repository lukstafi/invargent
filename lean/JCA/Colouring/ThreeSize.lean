import JCA.Colouring.ThreeProof
import JCA.Colouring.Controls

namespace JCA.Colouring.Three
open Pattern
variable {S X : Type} {rank : S → Nat} {k n m : Nat} (K : Kit rank) (T : Family k)

theorem size_label (j : Fin 3) : (label K j).nodes = 1 + 3 * rank K.f := by
  let v := fun i => truth K (decide (i = j))
  have b := K.fork_size (v 1) (v 2)
  have a := K.fork_size (v 0) (K.fork (v 1) (v 2))
  change (K.fork (v 0) (K.fork (v 1) (v 2))).nodes = _
  rcases Kit.cases3 j with rfl | rfl | rfl <;>
    simp [v,truth,K.two_size] at a b ⊢ <;> omega

theorem size_triple (p : Fin 3 → X) :
    size (tripleTerm K (fun i => hole (p i))) = 1 + 2 * rank K.f := by
  have b := K.pair_size (hole (p 1)) (hole (p 2))
  have a := K.pair_size (hole (p 0)) (K.pair (hole (p 1)) (hole (p 2)))
  have var (x : X) : size (hole x : Pattern rank X) = 1 := rfl
  dsimp only [tripleTerm]
  simp only [var] at a b
  omega

theorem written_d : written (D K k) = 2 + 18 * rank K.f := by
  simp only [D,written,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [K.repeated _ _ 0 (fun _ => rfl),K.repeated _ _ (4 * rank K.f) ?_,length_indices]
  · omega
  · intro j
    have eq := K.pair_size (lift (label K j)) (hole (r k))
    rw [size_lift,size_label,show size (hole (r k) : Pattern rank (Idx k)) = 1 from rfl] at eq
    omega

theorem written_c : written (C K T) = 2 + T.length * (4*rank K.f) := by
  simp only [C,written,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
  rw [K.repeated _ _ (3 * rank K.f) ?_,
    show 3*rank K.f + rank K.f = 4*rank K.f by omega]
  · have hy : size (hole (y k) : Pattern rank (Idx k)) = 1 := rfl
    rw [hy]; omega
  · intro p
    have eq := K.pair_size (tripleTerm K (fun i => hole (x (p i)))) (hole (r k))
    rw [size_triple K (fun i => x (p i)),
      show size (hole (r k) : Pattern rank (Idx k)) = 1 from rfl] at eq
    omega

theorem size_exact (G : Graph n m) :
    total (3*n+3*m+5) (D K (3*n+3*m)) (C K (Triples.tests G)) =
      3*n + 3*m + 11 + 18*rank K.f + (n + 3*m)*(4*rank K.f) := by
  rw [total,written_d,written_c,(shape K (Triples.tests G)).1,(shape K (Triples.tests G)).2,Triples.count]
  omega

theorem controls :
    Answer K (Triples.tests Controls.triangle) ∧
    ¬ Answer K (Triples.tests Controls.clique) := by
  rw [reduction,reduction]
  exact ⟨⟨id,arc_diff⟩,Controls.four⟩

end JCA.Colouring.Three
