import JCA.RationalSearch.Flatten
import JCA.RationalSearch.Search

namespace JCA.RationalSearch
variable {S X B : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X]
    (A : Alphabet S)

def fastTest (D C : Constraint rank X) := (Flatten.program D C).check A

/-- No enumeration of graph models is needed. The test solves a
    finite congruence problem, rejects label clashes and probes the
    residual classes one at a time. -/
theorem fastTest_iff (D C : Constraint rank X) :
    fastTest A D C = true ↔
      (∃ θ, Rational.Holds D θ) ∧ ∀ θ, Rational.Holds D θ → Rational.Holds C θ := by
  rw [fastTest,Program.check_iff]
  let base : Rational.Tree rank :=
    tree (n := 1) (fun _ => ⟨A.a,fun _ => 0⟩) 0
  have pre (z) (h : (Flatten.program D C).Model z) :
      Rational.Holds D (Flatten.read D C z base) :=
    (Flatten.edges_iff D C _ _ (Flatten.from_model D C h base) D
      (fun _ m => List.mem_append_left C m)).mp h.2
  constructor
  · rintro ⟨⟨z,h⟩,all⟩
    refine ⟨⟨_,pre z h⟩,?_⟩
    intro θ sat
    exact (Flatten.edges_iff D C _ _ (Flatten.assign_idx D C θ) C
      (fun _ m => List.mem_append_right D m)).mp (all _ (Flatten.to_model D C sat))
  · rintro ⟨⟨θ,h⟩,all⟩
    refine ⟨⟨_,Flatten.to_model D C h⟩,?_⟩
    intro z sat
    exact (Flatten.edges_iff D C _ _ (Flatten.from_model D C sat base) C
      (fun _ m => List.mem_append_right D m)).mpr (all _ (pre z sat))

variable (D C : Bool → Constraint rank X)

def fastVerify [DecidableEq B] (E : Constraint rank (X ⊕ B)) :=
  [false,true].all fun b => fastTest A (E ++ lift B (D b)) (lift B (C b))

theorem fastVerify_iff [DecidableEq B] (E : Constraint rank (X ⊕ B)) :
    fastVerify A D C E = true ↔ Accepts D C E := by
  simp only [fastVerify,List.all_eq_true,fastTest_iff,← row_iff,Accepts]
  constructor
  · intro h b; exact h _ (by cases b <;> simp)
  · exact fun h b _ => h b

variable (ss : Cover S) (xs : Cover X)

/-- The optimized and exhaustive checkers make the same decision on
    every candidate. -/
theorem fastVerify_eq [DecidableEq B] (bs : Cover B) :
    fastVerify A D C = verify ss xs bs D C := by
  funext E
  exact Bool.eq_iff_iff.mpr ((fastVerify_iff A D C E).trans
    (verify_iff ss xs bs A D C E).symm)

def fastStage (n : Nat) : Option (Constraint rank (X ⊕ (Fin n ⊕ Fin n))) :=
  let system := fun t : Trial rank X n => Rational.Presentation.system xs.items (present t)
  ((trials rank ss xs n).items.find? fun t => fastVerify A D C (system t)).map system

theorem fastStage_eq (n : Nat) : fastStage A D C ss xs n = stage ss xs D C n := by
  simp only [fastStage,stage,fastVerify_eq A D C ss xs ((range n).sum (range n)),List.find?_map]
  rfl

theorem fast_iff : (∃ n, (fastStage A D C ss xs n).isSome = true) ↔ Answer D C := by
  simp only [fastStage_eq,search_iff ss xs D C A]

end JCA.RationalSearch
