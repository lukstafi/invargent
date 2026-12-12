import JCA.LocalSlots.Reader
import JCA.LocalSlots.Samples

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

namespace Pins

variable (A : Pins r n) (m : Nat) (w : List (Fin n))

def residual : Restricted.Residual (A.program m) where
  arg
    | false => Sum.inr
    | true => Sum.inl
  field
    | false => Fin.elim0
    | true => id
  at_K := by rintro (_|_) _ <;> rfl
  at_U := by rintro (_|_) x; exact nomatch x; rfl

theorem independent : Restricted.Independent (A.program m) :=
  (Restricted.noCross_independent _ (A.residual m)).mp (A.apart m)

def word := List.replicate m A.donor ++ w.map A.goal

theorem letters : stream ((A.select w).program m) = A.word m w := by
  unfold stream
  change (List.ofFn Sum.inl ++ List.ofFn Sum.inr).map (profile ((A.select w).program m)) = _
  rw [List.map_append,word]
  congr 1
  · apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_ofFn,List.getElem_replicate,donor_profile]
      rfl
  · apply List.ext_getElem
    · simp
    · intro i h₁ h₂
      simp only [List.getElem_map,List.getElem_ofFn,goal_profile]
      rfl

variable (R : Reader r) {d : Nat} (ok : Linear.Recognizes R d) (syms : Roster S)
    (pos : 0 < d) (depth : ∀ j, (A.target j).depth ≤ d)

include ok syms pos depth in
theorem runs (diff : A.Distinct) :
    R.run (A.word m w) = true ↔ (Fixed.dedup w).length ≤ m := by
  let B := A.select w
  rw [← letters,ok (B.program m) (B.independent m) (B.bounded m pos (fun j => depth (w.get j)))
    (B.clear m),samples_iff A m w diff syms]

include ok syms pos depth in
theorem missed (diff : A.Distinct) (nonempty : 0 < n) :
    R.run (A.word (n-1) w) = true ↔ ∃ j, j ∉ w := by
  rw [runs A _ w R ok syms pos depth diff]
  constructor
  · intro small
    apply Classical.byContradiction
    intro h
    have all (j) : j ∈ Fixed.dedup w :=
      (Fixed.dedup_mem ..).mpr (Classical.byContradiction fun notIn => h ⟨_,notIn⟩)
    have c := Thesis.Tuples.length_bound (indices n).unique (fun j _ => all j)
    simp only [indices,List.length_ofFn] at c
    omega
  · rintro ⟨j,m⟩
    have incl : ∀ k ∈ Fixed.dedup w, k ∈ (indices n).items.erase j := by
      intro k present
      have ne : k ≠ j := fun e => m (e ▸ (Fixed.dedup_mem ..).mp present)
      exact (List.mem_erase_of_ne ne).mpr ((indices n).complete k)
    have c := Thesis.Tuples.length_bound (Fixed.dedup_unique w) incl
    rw [List.length_erase_of_mem ((indices n).complete j)] at c
    simpa only [indices,List.length_ofFn] using c

end Pins
end JCA.LocalSlots
