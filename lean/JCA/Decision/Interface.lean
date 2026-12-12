import JCA.Decision.Signature

namespace JCA.Decision.Syntax

structure Problem where
  arities : List Nat
  universal : List Bool
  premise : Row
  conclusion : Row
deriving Repr

inductive Result where
  | invalid
  | no
  | answer (equations : Row)
deriving Repr

namespace Problem
variable (p : Problem)

def rank (i : Fin p.arities.length) := p.arities.get i
def input (i : Fin p.universal.length) := p.universal.get i = true
instance : DecidablePred p.input := fun i => inferInstanceAs (Decidable (p.universal.get i = true))

abbrev System := Constraint p.rank (Fin p.universal.length)

/-- Only numbered expressions, Boolean quantifier tags and arities
    cross this interface. Malformed input has its own result. -/
def solve : Result :=
  match constant p.rank, readRow p.rank p.universal.length p.premise,
      readRow p.rank p.universal.length p.conclusion with
  | some t, some D, some C =>
    match decideRanked p.input t D C with
    | none => .no
    | some E => .answer (printRow E)
  | _,_,_ => .invalid

def Parsed (D C : p.System) :=
  Nonempty (Tree p.rank) ∧ printRow D = p.premise ∧ printRow C = p.conclusion

def WellFormed := ∃ D C, p.Parsed D C

def Solvable :=
  ∃ D C, p.Parsed D C ∧ HasPrefixAnswer p.input (fun _ : Unit => D) (fun _ => C)

def Correct : Result → Prop
  | .invalid => ¬ p.WellFormed
  | .no => p.WellFormed ∧ ¬ p.Solvable
  | .answer xs =>
    ∃ D C E : p.System, p.Parsed D C ∧ printRow E = xs ∧ Valid p.input (reopen E) ∧
      Answers (fun _ : Unit => D) (fun _ => C) (projects (reopen E))

theorem parsed_iff (D C : p.System) :
    p.Parsed D C ↔ (constant p.rank).isSome = true ∧
      readRow p.rank p.universal.length p.premise = some D ∧
      readRow p.rank p.universal.length p.conclusion = some C := by
  rw [Parsed,constant_iff,read_row,read_row]

theorem solve_correct : p.Correct p.solve := by
  unfold solve
  split
  · rename_i t D C valid pre post
    have parsed := (p.parsed_iff D C).mpr ⟨by rw [valid]; rfl,pre,post⟩
    split
    · rename_i miss
      refine ⟨⟨_,_,parsed⟩,?_⟩
      rintro ⟨D',C',other,ok⟩
      obtain ⟨_,a,b⟩ := (p.parsed_iff D' C').mp other
      rw [pre] at a
      rw [post] at b
      cases a; cases b
      have h := (ranked_iff p.input t D C).mpr ok
      rw [miss] at h
      contradiction
    · rename_i E ok
      exact ⟨D,C,E,parsed,rfl,ranked_sound p.input t D C ok⟩
  · rename_i bad
    rintro ⟨D,C,h⟩
    obtain ⟨hit,pre,post⟩ := (p.parsed_iff D C).mp h
    obtain ⟨t,ok⟩ := Option.isSome_iff_exists.mp hit
    exact bad t D C ok pre post

theorem invalid_iff : p.solve = .invalid ↔ ¬ p.WellFormed := by
  have h := p.solve_correct
  cases e : p.solve with
  | invalid =>
    rw [e] at h
    exact ⟨fun _ => h,fun _ => rfl⟩
  | no =>
    rw [e,Correct] at h
    exact ⟨fun a => by contradiction,fun a => (a h.1).elim⟩
  | answer xs =>
    rw [e,Correct] at h
    obtain ⟨D,C,_,parsed,_⟩ := h
    exact ⟨fun a => by contradiction,fun a => (a ⟨D,C,parsed⟩).elim⟩

theorem answer_iff : (∃ xs, p.solve = .answer xs) ↔ p.Solvable := by
  have h := p.solve_correct
  cases e : p.solve with
  | invalid =>
    exact ⟨fun ⟨_,a⟩ => by contradiction,
      fun ⟨D,C,h,_⟩ => ((p.invalid_iff.mp e) ⟨D,C,h⟩).elim⟩
  | no =>
    rw [e,Correct] at h
    exact ⟨fun ⟨_,a⟩ => by contradiction,fun ok => (h.2 ok).elim⟩
  | answer xs =>
    rw [e,Correct] at h
    obtain ⟨D,C,E,parsed,_,ok⟩ := h
    exact ⟨fun _ => ⟨D,C,parsed,Empty,reopen E,ok⟩,fun _ => ⟨_,rfl⟩⟩

end Problem
end JCA.Decision.Syntax
