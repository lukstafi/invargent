import JCA.Tiling.Shallow

namespace JCA.Tiling
open TwoObservations

variable {X S T' E C A B : Type} {N : Net S T' E C A B} {F : N.Facts}

def grow (v : Term X) : Nat → Term X
  | 0 => v
  | n+1 => .fork (grow v n) (grow v n)

theorem observe_perfect {Y : Type} (f : Y → Term X) (x : Y) (d : Nat) :
    observe f (perfect x d) = grow (f x) d := by
  induction d <;> simp_all [perfect,observe,grow]

theorem grow_pair (v : Term X) (n : Nat) :
    grow (.fork v v) n = grow v (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [grow,ih];rfl

namespace Net

variable {v : N.Input → Term X}

/-- At a joint input every permitted color of an array equals each
    probe. The argument works at an arbitrary joint input. -/
def Joint (N : Net S T' E C A B) (v : N.Input → Term X) := ∀ row, N.Premise row v

namespace Joint

theorem value (joint : N.Joint v) (row : Bool) (h : N.Input) :
    v h = observe v (N.view row h) := (N.premise_iff _ _).mp (joint row) h

theorem agree (joint : N.Joint v) (h : N.Input) :
    observe v (N.view false h) = observe v (N.view true h) :=
  (joint.value false h).symm.trans (joint.value true h)

theorem collapse (joint : N.Joint v) (k : Id N) (c : Ink N) (ok : N.permits k c) (j : Bool) :
    v (.raw c) = v (N.marker k j) := by
  have a := joint.agree (.check k j c ok)
  cases h : k.side
  · simpa [view,h,observe] using a
  · simpa [view,h,observe] using a.symm

theorem constant (joint : N.Joint v) (t : T') (x y : B) :
    v (.raw (.target (N.alphabet t) x)) = v (.raw (.target (N.alphabet t) y)) :=
  (joint.collapse (.target t) (.target (N.alphabet t) x) rfl false).trans
    (joint.collapse (.target t) (.target (N.alphabet t) y) rfl false).symm

theorem uniform (joint : N.Joint v) (k : Id N) (c : Ink N) (ok : N.permits k c) (j : Bool) :
    v (N.finalReg k j) = grow (v (.raw c)) (N.depth k) := by
  rw [joint.value (!k.side) (N.finalReg k j),finalReg,view,if_neg (Bool.not_eq_self _).mp,
    observe_perfect, joint.collapse k c ok j]

theorem copy (joint : N.Joint v) (e : E) (a : A) (ok : N.allowed (N.source e) a) :
    v (N.finalReg (.privateCopy e) false) = v (N.finalReg (.source (N.source e)) false) := by
  rw [joint.uniform (.privateCopy e) (.privateCopy e a) ⟨rfl,ok⟩,joint.uniform (.source (N.source e)) (.source (N.source e) a) ⟨rfl,ok⟩]
  exact congrArg (fun x => grow x (N.sourceDepth (N.source e)))
    (joint.agree (.transfer e a ok false))

theorem projection (joint : N.Joint v) (e : E) (a : A) (ok : N.allowed (N.source e) a)
    (b : B) (eq : N.image e a = .one b)
    (depth : N.targetDepth (N.target e) = N.sourceDepth (N.source e)) :
    v (N.finalReg (.privateCopy e) false) = v (N.finalReg (.target (N.target e)) false) := by
  have h := joint.agree (.transfer e a ok true)
  simp only [view,if_true,Bool.false_eq_true,if_false,observe,mapped,eq,paint] at h
  rw [joint.uniform (.privateCopy e) (.privateCopy e a) ⟨rfl,ok⟩,
    joint.uniform (.target (N.target e)) (.target (N.alphabet (N.target e)) b) rfl,
    h,depth_eq]
  where
    depth_eq : N.depth (.privateCopy e) = N.depth (.target (N.target e)) := depth.symm

theorem expansion (joint : N.Joint v) (e : E) (a : A) (ok : N.allowed (N.source e) a)
    (b c : B) (eq : N.image e a = .pair b c)
    (sizes : N.targetDepth (N.target e) = N.sourceDepth (N.source e)+1) :
    v (N.finalReg (.privateCopy e) false) = v (N.finalReg (.target (N.target e)) false) := by
  have h := joint.agree (.transfer e a ok true)
  simp only [view,if_true,Bool.false_eq_true,if_false,observe,mapped,eq,paint,joint.constant (N.target e) c b] at h
  rw [joint.uniform (.privateCopy e) (.privateCopy e a) ⟨rfl,ok⟩,
    joint.uniform (.target (N.target e)) (.target (N.alphabet (N.target e)) b) rfl,
      h,grow_pair,Net.depth,Net.depth,sizes]

end Joint

def firstOnly (N : Net S T' E C A B) (v : N.Input → Term X) : N.Output X where
  check k j := if k.side then v (N.finalReg k j) else .atom
  transfer _ _ := .atom

theorem first_ok (N : Net S T' E C A B) (F : N.Facts) (v : N.Input → Term X) :
    N.Conclusion F false v (N.firstOnly v) where
  check k j := by cases h : k.side <;> simp [firstOnly,h]
  transfer _ _ := rfl
  structureEq := by intro h; contradiction

def secondOnly (N : Net S T' E C A B) (v : N.Input → Term X) (t : T' → Term X) :
    N.Output X where
  check k j :=
    match k with
    | .target u => t u
    | .source _ => .atom
    | .privateCopy _ => v (N.finalReg k j)
  transfer e b := if b then t (N.target e) else .atom

theorem second_ok (t : T' → Term X) (h : N.Holds F v t) :
    N.Conclusion F true v (N.secondOnly v t) where
  check k _ := by cases k <;> rfl
  transfer _ b := by cases b <;> rfl
  structureEq _ := h

def both (N : Net S T' E C A B) (v : N.Input → Term X) : N.Output X where
  check k j := v (N.finalReg k j)
  transfer e _ := v (N.finalReg (.privateCopy e) false)

theorem both_ok (joint : N.Joint v)
    (sample : ∀ k, ∃ c, N.permits k c)
    (transfer : ∀ e b, v (N.finalReg (.privateCopy e) false) = v (N.finalReg (N.dest e b) false))
    (h : N.Holds F v (N.both v).targets) (row : Bool) :
    N.Conclusion F row v (N.both v) where
  check k j := by
    simp only [both]
    split
    · obtain ⟨c,ok⟩ := sample k
      rw [joint.uniform k c ok,joint.uniform k c ok]
    · rfl
  transfer e b := by cases row; exact rfl; exact transfer e b
  structureEq _ := h

def Feasible (N : Net S T' E C A B) (F : N.Facts) (X : Type := Empty) :=
  ∀ v : N.Input → Term X, ∃ o, ∀ row, N.Premise row v → N.Conclusion F row v o

theorem feasible_of_branches
    (second : ∀ v : N.Input → Term X, N.Premise true v → ∃ t, N.Holds F v t)
    (bothRows : ∀ v : N.Input → Term X, N.Joint v → ∀ row, N.Conclusion F row v (N.both v)) :
    N.Feasible F X := by
  intro v
  by_cases r : N.Premise true v
  · by_cases l : N.Premise false v
    · have joint : N.Joint v := by intro row;cases row <;> assumption
      exact ⟨N.both v,fun row _ => bothRows v joint row⟩
    · obtain ⟨t,h⟩ := second v r
      refine ⟨N.secondOnly v t,?_⟩
      intro row p
      cases row
      · exact (l p).elim
      · exact second_ok t h
  · refine ⟨N.firstOnly v,?_⟩
    intro row p
    cases row
    · exact N.first_ok F v
    · exact (r p).elim

end Net
end JCA.Tiling
