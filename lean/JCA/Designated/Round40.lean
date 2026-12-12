import JCA.Designated.Promoted

namespace JCA.Designated.Ports.Round40
open Pattern

/-- Positions are G, r, k, H, a block of data and ports, and E.
    The input tells which positions of the late universal block are ports. -/
abbrev Pos (m : Nat) := Fin (m+5)

abbrev r (m : Nat) : Pos m := ⟨1,by omega⟩
abbrev k (m : Nat) : Pos m := ⟨2,by omega⟩
abbrev block (m : Nat) (i : Pos m) := 4 ≤ i.val ∧ i.val < m+4
abbrev U (m : Nat) (i : Pos m) := i = r m ∨ i = k m ∨ block m i
abbrev K (m : Nat) (i : Pos m) := i = k m

variable {m : Nat} {S : Type} {rank : S → Nat} (port : Pos m → Prop)

abbrev T (port : Pos m → Prop) (i : Pos m) := K m i ∨ (block m i ∧ port i)

theorem final : Final (U m) (K m) (T port) (reflexive (U m)) := by
  refine ⟨fun _ h => .inl h,?_⟩
  rintro i hi new u hu ⟨lt,j,l,r,alt⟩
  have late := (hi.resolve_left new).1
  have upper : u.val < m+4 := by
    rcases hu with h | h | h
    · rw [h]; exact (show 1 < m+4 by omega)
    · rw [h]; exact (show 2 < m+4 by omega)
    · exact h.2
  have between : block m j := by unfold block at *; omega
  exact alt ⟨fun _ => .inr (.inr between),fun _ => .inr (.inr late)⟩

variable (J : Pattern rank (Pos m)) (g : S)
    (args : Fin (rank g) → Pattern rank (Pos m)) (rest : System rank (m+5))

def premise (J : Pattern rank (Pos m)) : System rank (m+5) := [⟨hole 0,J⟩]

def conclusion (g : S) (args : Fin (rank g) → Pattern rank (Pos m))
    (rest : System rank (m+5)) : System rank (m+5) :=
  ⟨hole (k m),node g args⟩ :: rest

variable (data : ∀ i, occurs i J → block m i ∧ ¬ port i)
    (tagged : occurs (r m) (node g args))

include data tagged in
theorem tests :
    Tests (U m) (K m) (T port) (fun _ : Unit => premise J) (fun _ => conclusion g args rest) := by
  intro i key
  cases (show i = k m from key)
  refine ⟨(),r m,⟨.inl rfl,?_⟩,?_,g,args,.head _,tagged⟩
  · simp [T,K,k,r,block,Fin.ext_iff]
  · intro e h x occ
    cases List.mem_singleton.mp h
    rcases occ with first | used
    · cases (show x = (0 : Pos m) from first)
      simp [Independent,T,K,k,r,block,Fin.ext_iff,Fin.lt_def]
    · obtain ⟨late,notPort⟩ := data x used
      have diff : x ≠ r m ∧ x ≠ k m := by
        simp only [r,k,ne_eq,Fin.ext_iff]
        unfold block at late
        omega
      exact ⟨fun h => h.elim diff.2 (fun h => notPort h.2),diff.1,.inl (.inr (.inr late))⟩

variable [DecidablePred port] (A : Alphabet rank) (pub : Comparison (m+5)) (priv : Mask (m+5))

include A data tagged in
theorem promotion :
    HasLead (U m) (K m) (reflexive (U m)) (T port) .both
      (fun _ : Unit => premise J) (fun _ => conclusion g args rest) pub priv ↔
    HasLead (U m) (T port) (reflexive (U m)) (T port) .both
      (fun _ : Unit => premise J) (fun _ => conclusion g args rest) pub priv :=
  transfer A (tests port J g args rest data tagged) (final port)

include A data tagged in
theorem strong :
    HasLead (U m) (K m) (reflexive (U m)) (T port) .both
      (fun _ : Unit => premise J) (fun _ => conclusion g args rest) pub priv ↔
    HasLead (U m) (T port) (reflexive (U m)) (T port) .strong
      (fun _ : Unit => premise J) (fun _ => conclusion g args rest) pub priv :=
  (promotion port J g args rest data tagged A pub priv).trans
    (same_set A (tests port J g args rest data tagged) (final port)).symm

end JCA.Designated.Ports.Round40
