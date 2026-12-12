import JCA.FixedSamples.Feasible
import JCA.FixedSamples.Pairs

namespace JCA.FixedSamples
open DAG

variable {S : Type} {m : Nat}

def Many (S : Type) := ∃ a b : S, a ≠ b

theorem other (many : Many S) (s : S) : ∃ t, t ≠ s := by
  obtain ⟨a,b,ne⟩ := many
  by_cases same : b = s
  · exact ⟨a,same ▸ ne⟩
  · exact ⟨b,same⟩

variable {p : Column S m → Column S m}

/-- A premise class disconnected from the diagonal column with the
    same low value can change without moving any constant. -/
theorem change_class (ok : ConstantOn p low)
    {v : Column S m} (free : p v ≠ p (diagonal (low v))) (s : S) :
    ∃ f : Column S m → S, Fixes f ∧ ConstantOn p f ∧ f v = s ∧
      ∀ w, p w ≠ p v → f w = low w := by
  classical
  let f := fun x => if p x = p v then s else low x
  refine ⟨f,?_,fun i j h => by simp [f,h,ok _ _ h],if_pos rfl,fun w ne => if_neg ne⟩
  intro a
  have ne : p (diagonal a) ≠ p v := by
    intro h
    have same : a = low v := ok _ _ h
    exact free (by rw [← same]; exact h.symm)
  exact if_neg ne

theorem separated (many : Many S) (ok : ConstantOn p low)
    {v w : Column S m} (forced : ∀ f : Column S m → S,
      Fixes f → ConstantOn p f → f v = f w) : p v = p w := by
  have same := forced low low_fixes ok
  by_cases eq : p v = p w
  · exact eq
  obtain ⟨s,ne⟩ := other many (low v)
  by_cases fixed : p v = p (diagonal (low v))
  · have free : p w ≠ p (diagonal (low w)) := by
      intro h
      exact eq (fixed.trans (by rw [same]; exact h.symm))
    obtain ⟨f,a,b,c,d⟩ := change_class ok free s
    exact (ne (c.symm.trans ((forced f a b).symm.trans (d v eq)))).elim
  · obtain ⟨f,a,b,c,d⟩ := change_class ok fixed s
    exact (ne (c.symm.trans ((forced f a b).trans ((d w (Ne.symm eq)).trans same.symm)))).elim

variable [DecidableEq S]
attribute [local instance] tupleEq

def multiple (ss : Space S) := ss.pairs.list.any fun p => decide (p.1 ≠ p.2)

theorem multiple_iff (ss : Space S) : multiple ss ↔ Many S := by
  simp [multiple,Many,List.any_eq_true,ss.pairs.complete]

def agrees {A B : Type} [DecidableEq B] (D : Links A) (f : A → B) :=
  D.all (fun e => decide (f e.1 = f e.2))

@[simp] theorem agrees_iff {A B : Type} [DecidableEq B] (D : Links A) (f : A → B) :
    agrees D f ↔ Agrees D f := by simp [agrees,List.all_eq_true,Agrees]

def check (ss : Space S) (D C : Links (Column S m)) :=
  agrees D low && (!multiple ss || agrees C (partition D))

theorem check_iff (ss : Space S) (D C : Links (Column S m)) :
    check ss D C ↔ Agrees D low ∧
      ∀ f : Column S m → S, Fixes f → Agrees D f → Agrees C f := by
  rw [check,Bool.and_eq_true,agrees_iff]
  apply and_congr_right
  intro h
  have ok := (partition_iff D _).mp h
  by_cases many : Many S
  · simp only [(multiple_iff ss).mpr many,Bool.not_true,Bool.false_or,agrees_iff]
    constructor
    · intro consequences f _ hd e he
      exact (partition_iff D _).mp hd _ _ (consequences _ he)
    · intro force e mem
      exact separated many ok (fun f fix legal => force f fix ((partition_iff D f).mpr legal) e mem)
  · have no : multiple ss = false := Bool.eq_false_iff.mpr (mt (multiple_iff ss).mp many)
    exact ⟨fun _ f _ _ e _ => Classical.byContradiction fun ne => many ⟨_,_,ne⟩,
      fun _ => by simp [no]⟩

end JCA.FixedSamples
