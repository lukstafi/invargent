import JCA.Repeated.Undecidable

namespace JCA.Repeated.TapeMachine
open LinearExamples Branching Binary Colouring History Size
open JCA.Repeated.Stacks

variable {S Q A : Type} {r : S → Nat} [DecidableEq Q] [DecidableEq A]
  (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A) (P : Padding r)

theorem linear : Universal.WrittenLinear List.length (quantified M qs as P) := by
  apply Universal.writtenLinear (engine M).diagram (moves qs as) (views qs as) (checks qs as)
    P (start M) [] as id
  intro w
  let ls := History.letters (moves qs as) (views qs as) (checks qs as)
  let rs := (engine M).diagram.table (moves qs as) (checks qs as)
  have zero : Universal.bill ls rs [] = 0 := rfl
  change mass ls rs (start M w) = mass ls rs (start M []) + Universal.bill ls rs w
  simp only [start,visible,live,Turing.Window.initial,mass_pair,Universal.on_tape,zero]
  omega

include P in
/-- Each language recognized on a two-way Turing tape has a single
    fixed premise and sample. The written conclusion grows linearly
    in the length of the input word. -/
theorem language {L : List Bool → Prop} (t : Turing.Diagonal.Program) (h : t.Language L) :
    ∃ p, ∃ d : Eqn r (Names 6 p), ∃ c : List Bool → Eqn r (Names 6 p),
      ∃ z : Fin p → Tree r, ∃ b k : Nat,
        (blanks 6 z).count none = 2 ∧ (∀ i, (blanks 6 z).count (some i) = 1) ∧
        ∀ w, b + w.length ≤ written [c w] ∧ written [c w] ≤ b + w.length * k ∧
          (Prefix (Repeated.U 6 p) [d] [c w] [Repeated.sample 6 z] ↔ L w) ∧
          Prefix (Repeated.U 6 p) [d] [c w] [splitSample 6 z] := by
  let F := quantified t.machine t.statesCover t.alphabet P
  let T := F.family
  obtain ⟨b,k,cost⟩ := linear t.machine t.statesCover t.alphabet P
  refine ⟨_,merge P T.premise,fun w => first P (T.conclusion (t.word w)),T.inputs,b,k,
    saved_count _ _,data_count _,?_⟩
  intro w
  have ok := quantified_iff t.machine t.statesCover t.alphabet P (t.word w)
  have size := cost (t.word w)
  rw [show (t.word w).length = w.length from List.length_map _] at size
  rw [first_eq P _ ok.2.1.2.1,prefix_merge,prefix_merge]
  exact ⟨size.1,size.2,ok.1.trans (h w),ok.2.2.1⟩

end JCA.Repeated.TapeMachine
