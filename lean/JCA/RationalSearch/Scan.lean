import JCA.RationalSearch.Plain

namespace JCA.RationalSearch
variable {S X : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X]
    (ss : Cover S) (xs : Cover X) (L : RationalWire.Alphabet rank)
    (P : RationalWire.Plain rank X)

abbrev Packed (rank : S → Nat) (X : Type) :=
  Σ n : Nat, Eqn rank (X ⊕ (Fin n ⊕ Fin n))

/-- Executable bounded search through sizes 0 to k inclusive. -/
def scan (k : Nat) : Option (Packed rank X) :=
  (List.range (k+1)).findSome? fun n =>
    (packedStage ss xs L P n).map (Sigma.mk n)

theorem scan_sound {k : Nat} {a : Packed rank X} (hit : scan ss xs L P k = some a) :
    a.1 ≤ k ∧ ∀ b, RationalReplay.Satisfies [P.D b] [P.C b] (Rational.projects [a.2]) := by
  obtain ⟨n,m,h⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨e,eq,rfl⟩ := Option.map_eq_some'.mp h
  exact ⟨Nat.le_of_lt_succ (List.mem_range.mp m),packed_sound ss xs L P eq⟩

theorem scan_iff (k : Nat) : (scan ss xs L P k).isSome = true ↔
    ∃ n, n ≤ k ∧ (packedStage ss xs L P n).isSome = true := by
  simp [scan,Nat.lt_succ_iff]

theorem eventually_always :
    P.Yes ↔ ∃ n, ∀ k, n ≤ k → (scan ss xs L P k).isSome = true := by
  rw [← packed_iff ss xs L P]
  constructor
  · rintro ⟨n,h⟩
    exact ⟨n,fun k le => (scan_iff ..).mpr ⟨n,le,h⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨k,_,m⟩ := (scan_iff ..).mp (h n (Nat.le_refl n))
    exact ⟨k,m⟩

end JCA.RationalSearch
