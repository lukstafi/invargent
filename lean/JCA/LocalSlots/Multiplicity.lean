import JCA.LocalSlots.Matching
import JCA.LocalSlots.Vocabulary

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

namespace Pins

variable (A : Pins r n) (m : Nat)
local notation "P" => A.program m

def donor : Profile r := ((lift A.atom,lift A.atom),(hole 0,hole 0))

def goal (j : Fin n) : Profile r := ((hole 0,lift A.atom),(lift (A.target j),lift (A.target j)))

theorem norm_hole [DecidableEq X] (x : X) : norm (r := r) (hole x) = hole 0 := by
  simp [norm,label,sub,vars]

theorem norm_lift [DecidableEq X] (t : Tree r) : norm (lift t : Pattern r X) = lift t :=
  sub_lift ..

theorem donor_profile (i : Fin m) : profile P (.inl i) = A.donor := by
  simp only [profile,shape,combined,program,sub_lift,norm_lift,norm_hole,donor]
  simp only [sub,norm_hole]

theorem goal_profile (j : Fin n) : profile P (.inr j) = A.goal j := by
  simp only [profile,shape,combined,program,sub_lift,norm_lift,norm_hole,goal]
  simp only [sub,norm_lift]

private theorem mapped (f : Fin n → X) : List.ofFn f = (indices n).items.map f := by
  apply List.ext_getElem
  · simp [indices]
  · intro i h₁ h₂; simp [indices]

attribute [local instance] Decision.termEq
variable [DecidableEq S]

theorem counts (i : Profile r) :
    number P i = (if A.donor = i then m else 0) + count (indices n).items A.goal i := by
  change count (List.ofFn Sum.inl ++ List.ofFn Sum.inr) (profile P) i = _
  rw [mapped,mapped]
  simp only [count,fiber,List.filter_append,List.filter_map,List.length_append,
    List.length_map,Function.comp_def,donor_profile,goal_profile]
  split <;> simp_all [indices]
  rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_ofFn]

theorem same {k l : Nat} (lo : k ≤ m) (hi : k ≤ l) (i : Profile r) :
    clipped P k i = clipped (A.program l) k i := by
  rw [clipped,clipped,counts,counts]
  split <;> omega

/-- For any family of n distinct ground targets below the height bound,
    fewer than n copies of the donor profile do not suffice. -/
theorem lower (diff : A.Distinct) (syms : Roster S) {k d : Nat} (pos : 0 < d)
    (depth : ∀ j, (A.target j).depth ≤ d) (bound : Threshold r d k) : n ≤ k := by
  apply Nat.le_of_not_lt
  intro lt
  have eq := bound (A.program n) (A.program k)
    (A.apart n) (A.bounded n pos depth) (A.clear n)
    (A.apart k) (A.bounded k pos depth) (A.clear k)
    (A.same n (Nat.le_of_lt lt) (Nat.le_refl _))
  rw [A.raw n diff syms,A.raw k diff syms] at eq
  exact Nat.not_le_of_lt lt (eq.mp (Nat.le_refl _))

omit [DecidableEq S] in
theorem dictionary_size (diff : A.Distinct) {d : Nat} {words : List (Pattern (wire r) Nat)}
    (pos : 0 < d) (depth : ∀ j, (A.target j).depth ≤ d)
    (D : Dictionary r d words) : n ≤ words.length := by
  classical
  obtain ⟨p,mem,h⟩ := D (A.program n) (A.apart n) (A.bounded n pos depth)
    _ (A.sufficient n (Nat.le_refl _))
  obtain ⟨v,_,pair,inj,_⟩ := A.matching n diff h
  have diff (i j) (e : p (.inr i) = p (.inr j)) : i = j :=
    inj i j (hole.inj ((pair i).1.symm.trans
      ((congrArg (load (A.program n)).term e).trans (pair j).1)))
  have incl (x) (hx : x ∈ List.ofFn (fun j => p (.inr j))) : x ∈ words := by
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp hx
    exact mem _
  simpa only [List.length_ofFn] using
    Thesis.Tuples.length_bound (Constants.nodup_ofFn diff) incl

end Pins
end JCA.LocalSlots
