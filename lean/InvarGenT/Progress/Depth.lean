import InvarGenT.Progress.Matrix

namespace InvarGenT.Progress

def peak {n : Nat} (f : Fin n → Nat) : Nat := (List.ofFn f).foldr max 0

theorem below {n : Nat} (f : Fin n → Nat) (i : Fin n) : f i ≤ peak f := by
  suffices ∀ xs : List Nat, f i ∈ xs → f i ≤ xs.foldr max 0 from
    this _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  intro xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    intro mem
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with same|tail
    · rw [same]; exact Nat.le_max_left ..
    · exact Nat.le_trans (ih tail) (Nat.le_max_right ..)

def depth : Pat → Nat
  | .wild | .bind _ => 0
  | .both p q => max (depth p) (depth q)
  | .ctor _ args => peak (fun i => depth (args i)) + 1

theorem deep_enough {d p} (bound : depth p ≤ d) : FitsDepth d p := by
  induction p generalizing d with
  | wild => exact .wild
  | bind => exact .bind
  | both _ _ l r =>
    rw [depth,Nat.max_le] at bound
    exact .both (l bound.1) (r bound.2)
  | ctor _ args ih =>
    rw [depth] at bound
    cases d with
    | zero => omega
    | succ d =>
      exact .block fun i => ih i (Nat.le_trans (below (fun j => depth (args j)) i)
        (Nat.le_of_succ_le_succ bound))

namespace Matrix
open Runtime View
variable {V : Type} {M : Machine V} {s : Scope} {mode : Mode}
    {inv : Invariant} {ext : External} {t : Ty}

def need (A : Matrix) := peak (fun i => depth (A.p i))

theorem enough (A : Matrix) (i) : FitsDepth A.need (A.p i) :=
  deep_enough (below (fun j => depth (A.p j)) i)

theorem unguarded (A : Matrix) (mem : M.Storage s) (none : ∀ i, A.m i = 0) :
    A.covers s.ctor (Live (HasAt mode inv ext M.heap)) A.need t ↔
      ∀ v, HasAt mode inv ext M.heap v t → ∃ i vs, Matches M.heap (A.p i) v vs := by
  constructor
  · intro ok v value
    obtain ⟨_,legal,obs⟩ := observe (possible := Live (HasAt mode inv ext M.heap)) mem.known (fun _ _ h => ⟨_,h⟩) A.need value
    obtain ⟨i,_,pat,_⟩ := ok _ legal
    obtain ⟨_,hit,_⟩ := pat.matching obs
    exact ⟨i,_,hit⟩
  · intro all a legal
    obtain ⟨v,h,obs⟩ := realize mem legal
    obtain ⟨i,vs,hit⟩ := all v h
    obtain ⟨_,cap,_⟩ := capture_of (A.enough i) hit legal obs
    exact ⟨i,_,cap,fun j => Fin.elim0 (Fin.cast (none i) j)⟩

end Matrix
end InvarGenT.Progress
