import JCA.LocalSlots.Words
import JCA.LocalSlots.Digits

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

namespace Pins

abbrev Mask (n : Nat) := Fin n → Bool

def masks (n : Nat) : List (Mask n) := Decision.tuples n fun _ => [false,true]

theorem distinct_masks (n : Nat) : (masks n).Nodup :=
  Constants.distinct_tuples _ fun _ => by simp

theorem many_masks (n : Nat) : (masks n).length = 2 ^ n := by
  unfold masks
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Decision.tuples,Nat.pow_succ]
    simp only [List.flatMap_cons,List.flatMap_nil,List.length_append,List.length_map,List.length_nil,ih]
    omega

def yes (f : Mask n) := (indices n).items.filter f
def no (f : Mask n) := (indices n).items.filter fun j => !(f j)

variable (A : Pins r n) (R : Reader r)

def state (f : Mask n) := R.scan ((yes f).map A.goal)

variable (nonempty : 0 < n) (diff : A.Distinct) {d : Nat} (ok : Linear.Recognizes R d) (syms : Roster S)
    (pos : 0 < d) (depth : ∀ j, (A.target j).depth ≤ d)

include nonempty diff ok syms pos depth

theorem difference (f g : Mask n) :
    R.run (A.word (n-1) (no f ++ yes g)) = true ↔
      ∃ j, f j = true ∧ g j = false := by
  rw [A.missed _ R ok syms pos depth diff nonempty]
  simp [yes,no,(indices n).complete]

theorem distinguish (f g : Mask n) (e : A.state R f = A.state R g) : f = g := by
  have incl (u v : Mask n) (h : A.state R u = A.state R v) (j)
      (hit : u j = true) : v j = true := by
    have equal : R.run (A.word (n-1) (no u ++ yes u)) =
        R.run (A.word (n-1) (no u ++ yes v)) := by
      simp only [word,List.map_append,← List.append_assoc]
      exact R.swap h _
    cases dest : v j with
    | true => rfl
    | false =>
      have a := (A.difference R nonempty diff ok syms pos depth u v).mpr ⟨j,hit,dest⟩
      obtain ⟨i,h₁,h₂⟩ := (A.difference R nonempty diff ok syms pos depth u u).mp (equal.trans a)
      exact h₂.symm.trans h₁
  funext j
  exact Bool.eq_iff_iff.mpr ⟨incl f g e j,incl g f e.symm j⟩

/-- A different state for each subset of n target types. Prefix the
    complementary targets and n−1 donors to test for a missing value. -/
theorem states_lower : 2 ^ n ≤ R.states.length := by
  classical
  have nd : ((masks n).map (A.state R)).Nodup := List.pairwise_map.mpr
    (List.Pairwise.imp (fun ne e => ne (A.distinguish R nonempty diff ok syms pos depth _ _ e))
      (distinct_masks n))
  have bound := Thesis.Tuples.length_bound nd (fun _ _ => R.all _)
  simpa only [List.length_map,many_masks] using bound

end Pins

/-- A triply exponential state lower bound at fixed b = p = 2. -/
theorem Colours.states_lower {b : Nat} (h : 0 < b) (p d : Nat)
    (R : Reader (rank b p)) (ok : Linear.Recognizes R (d+2)) :
    2^(b^(p^(d+1))) ≤ R.states.length :=
  (pins h p d).states_lower R (Nat.pow_pos h) (distinct h p d) ok (alphabet b)
    (Nat.zero_lt_succ _) (fun j => depth h j)

end JCA.LocalSlots
