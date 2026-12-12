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

theorem injective (v w : List A)
    (eq : (quantified M qs as P).family.conclusion v =
      (quantified M qs as P).family.conclusion w) : v = w := by
  have init : start M v = start M w := Indexed.recovers (engine M).diagram
    (moves qs as) (views qs as) (checks qs as) P (start M) eq
  exact congrArg (fun x => x.v.r) (visible_inj init)

theorem word_inj (p : Turing.Diagonal.Program) (v w : List Bool) (eq : p.word v = p.word w) :
    v = w := by
  induction v generalizing w with
  | nil => simpa [Turing.Diagonal.Program.word] using eq.symm
  | cons a v ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      obtain ⟨letters,tail⟩ := List.cons.inj eq
      rw [(Turing.Diagonal.distinct _ _ _).mp letters,ih w tail]

include P in
/-- Each language recognized on a two-way Turing tape has a single
    fixed premise and sample. The written conclusion grows linearly
    in the length of the input word. -/
theorem language {L : List Bool → Prop} (t : Turing.Diagonal.Program) (h : t.Language L) :
    ∃ p, ∃ d : Eqn r (Names 6 p), ∃ c : List Bool → Eqn r (Names 6 p),
      ∃ z : Fin p → Tree r, ∃ b k : Nat,
        (∀ v w, c v = c w → v = w) ∧
        (blanks 6 z).count none = 2 ∧ (∀ i, (blanks 6 z).count (some i) = 1) ∧
        ∀ w, b + w.length ≤ written [c w] ∧ written [c w] ≤ b + w.length * k ∧
          (Prefix (Repeated.U 6 p) [d] [c w] [Repeated.sample 6 z] ↔ L w) ∧
          Prefix (Repeated.U 6 p) [d] [c w] [splitSample 6 z] := by
  obtain ⟨p,d,c,z,b,k,inj,cost,count,others,ok⟩ :=
    Indexed.one P _ _ _ (quantified_iff t.machine t.statesCover t.alphabet P)
      (linear t.machine t.statesCover t.alphabet P) (injective t.machine t.statesCover t.alphabet P)
  refine ⟨p,d,fun w => c (t.word w),z,b,k,fun v w e => word_inj t v w (inj _ _ e),
    count,others,?_⟩
  intro w
  have size := cost (t.word w)
  rw [show (t.word w).length = w.length from List.length_map _] at size
  exact ⟨size.1,size.2,(ok _).1.trans (h w),(ok _).2⟩

end JCA.Repeated.TapeMachine
