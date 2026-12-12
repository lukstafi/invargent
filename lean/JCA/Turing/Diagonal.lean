import JCA.Turing.Decision

namespace JCA.Turing.Diagonal

variable {I : Type u} (make : Program → I) (yes : I → Prop)

/-- With codes as inputs, a recognizer need only halt for positive
    instances. Malformed inputs have no specified behavior. -/
def Program.Recognizes (r : Program) := ∀ p, r.Accepts p.encode ↔ yes (make p)

theorem no_complement (equiv : ∀ p, yes (make p) ↔ p.Self) :
    ¬ ∃ r : Program, r.Recognizes make (fun i => ¬ yes i) := by
  rintro ⟨r,correct⟩
  have paradox : r.Self ↔ ¬ r.Self := (correct r).trans (not_congr (equiv r))
  exact iff_not_self paradox

theorem no_decider (equiv : ∀ p, yes (make p) ↔ p.Self) :
    ¬ ∃ d : Decider, d.Decides make yes := by
  rintro ⟨d,ok⟩
  apply no_complement make yes equiv
  refine ⟨d.select false,fun p => ?_⟩
  obtain ⟨halts,reports⟩ := ok p
  exact (d.select_iff _ _).trans ((d.false_iff halts).trans (not_congr reports))

theorem self_halting : ¬ ∃ d : Decider, d.Decides id Program.Self :=
  no_decider _ _ (fun _ => Iff.rfl)

theorem not_recognizable : ¬ ∃ r : Program, r.Recognizes id (fun p => ¬ p.Self) :=
  no_complement _ _ (fun _ => Iff.rfl)

/-- An arbitrary instance encoding and a word problem solver are enough
    to run a decision procedure if their composition with the reduction
    is realized by a machine on the original code words. -/
theorem pipeline {Y : Type v} (format : I → Y) (solve : Y → Bool)
    (equiv : ∀ p, yes (make p) ↔ p.Self)
    (correct : ∀ i, solve (format i) = true ↔ yes i) :
    ¬ ∃ d : Decider, ∀ p, d.Reports p.encode (solve (format (make p))) := by
  rintro ⟨d,run⟩
  apply no_decider make yes equiv
  refine ⟨d,fun p => ⟨(d.accepts_iff _).mpr ⟨_,run p⟩,?_⟩⟩
  rw [← correct]
  exact ⟨fun t => d.unique (run p) t,fun e => e ▸ run p⟩

end JCA.Turing.Diagonal
