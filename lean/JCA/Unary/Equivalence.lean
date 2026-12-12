import JCA.Unary.Readout
import JCA.Unary.Assignment

namespace JCA.Unary.CNF
open Binary JCA.Words
variable {A X : Type}

theorem side_lengths {s : System A X} {p} (hp : p ∈ s) :
    p.1.length + p.2.length ≤ (symbols s).length := by
  induction s with
  | nil => contradiction
  | cons q t ih =>
    rw [show symbols (q :: t) = q.1 ++ q.2 ++ symbols t from List.flatMap_cons,
      List.length_append,List.length_append]
    rcases List.mem_cons.mp hp with rfl | tail
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

theorem model_correct {s : System A X} {l : X → Nat} (yes : Balanced s l)
    (fits : ∀ x, l x < 2 ^ (symbols s).length) : Models (model l) (generate s) := by
  apply (generated _ _).mpr
  refine ⟨fun _ => rfl,fun p m => ?_⟩
  have lim := side_lengths m
  obtain ⟨left,hl⟩ := model_word fits (w := p.1) (by omega)
  obtain ⟨right,hr⟩ := model_word fits (w := p.2) (by omega)
  simp only [test,combined,indexed,equals,model_sum]
  exact ⟨⟨hl,hr⟩,(read_iff _ _ _).mp (left.trans ((yes p m).trans right.symm))⟩

theorem generate_complete {s : System A X} (yes : Unary.Sat s) :
    ThreeSAT.Sat (generate s) := by
  obtain ⟨σ,ok⟩ := yes
  obtain ⟨l,h,fits⟩ := (Small.bounded_iff s).mp ⟨_,balanced ok⟩
  exact ⟨model l,model_correct h fits⟩

theorem generate_iff [Subsingleton A] (s : System A X) :
    ThreeSAT.Sat (generate s) ↔ Unary.Sat s :=
  ⟨fun ⟨_,ok⟩ => ⟨_,generate_sound ok⟩,generate_complete⟩

end JCA.Unary.CNF
