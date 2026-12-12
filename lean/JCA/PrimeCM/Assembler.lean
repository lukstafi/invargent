import JCA.PrimeCM.AssemblerSimulate

namespace JCA.PrimeCM.Assembler
open Repeated CM2

variable {M : Code} {x y : Point}

theorem Hop.prepend (h : Hop M x y) (t : Terminates M y) : Terminates M x := by
  obtain ⟨z,path,last⟩ := t
  refine ⟨z,?_,last⟩
  cases h with
  | jump s => exact .more s path
  | fall s u v => exact .more s (.more u (.more v path))

private theorem shorten (s : Step M x y) {k : Nat}
    (h : (program M).stops k (view M x) = true) :
    ∃ l, l < k ∧ (program M).stops l (view M y) = true := by
  cases k with
  | zero => simp [Program.stops,advance M s] at h
  | succ k => exact ⟨k,Nat.lt_succ_self _,by simpa [Program.stops,advance M s] using h⟩

theorem Hop.shorten (s : Hop M x y) {k : Nat}
    (h : (program M).stops k (view M x) = true) :
    ∃ l, l < k ∧ (program M).stops l (view M y) = true := by
  cases s with
  | jump s => exact Assembler.shorten s h
  | fall s u v =>
    obtain ⟨a,ha,first⟩ := Assembler.shorten s h
    obtain ⟨b,hb,second⟩ := Assembler.shorten u first
    obtain ⟨c,hc,third⟩ := Assembler.shorten v second
    exact ⟨c,by omega,third⟩

variable {Q : Type} [DecidableEq Q] (p : Program Q) (qs : Binary.Cover Q)

/-- The starting configuration is arbitrary. Repeated states in
    the cover cause no ambiguity because every jump uses the first copy. -/
theorem reduction (v : Config Q) :
    Terminates (compile p qs) (enter qs v) ↔ p.Halts v := by
  constructor
  · intro t
    rw [← exact_run,Program.halts_iff] at t
    obtain ⟨k,h⟩ := t
    induction k using Nat.strongRecOn generalizing v with
    | ind k ih =>
      cases e : p.next v with
      | none => exact .done e
      | some w =>
        obtain ⟨l,lt,tail⟩ := (simulate p qs e).shorten h
        exact .more e (ih l lt w tail)
  · intro t
    induction t with
    | done h => exact finish p qs h
    | more s _ ih => exact (simulate p qs s).prepend ih

end JCA.PrimeCM.Assembler
