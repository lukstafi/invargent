import JCA.StackLog.Rigid
import JCA.Programs.Linear

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

open Programs.Fixed
variable (M : List (Edge Q A)) (qs : Binary.Cover Q) (as : Binary.Cover A)
    [DecidableEq Q] [DecidableEq A] (p : Q) (z : Config Q A)

def startTerm : Term (Token M) (Option Bool) :=
  .fork (.fork (.leaf (.inl (.state p))) (.leaf (.inl .bottom))) (.leaf (.inr none))

/-- One rigid system per machine, entry state and exit configuration.
    The input word is supplied as the value of the third variable. -/
def fixed := system M qs as z (some false) (some true) (startTerm M p) Counter.three

theorem fixed_iff (w : List A) :
    (∃ d, (fixed M qs as p z).Solves d ∧ d none = word M w) ↔
    Stacks.Run M ⟨p,[],w⟩ z := by
  rw [← valid_iff]
  have iff (d : Option Bool → Log M) (h : d none = word M w) :
      (fixed M qs as p z).Solves d ↔ Valid M z ⟨p,[],w⟩ (d (some false)) (d (some true)) := by
    apply solves
    simp only [startTerm,value,h]
    rfl
  constructor
  · rintro ⟨d,k,h⟩; exact ⟨_,_,(iff d h).mp k⟩
  · rintro ⟨t,u,k⟩
    let d : Option Bool → Log M := fun i => i.elim (word M w) (fun b => if b then u else t)
    exact ⟨d,(iff d rfl).mpr k,rfl⟩

omit [DecidableEq Q] [DecidableEq A] in
theorem extend_size (w : List A) (t : Log M) :
    Pin.size (extend M w t) = Pin.size t + 2 * w.length := by
  induction w generalizing t with
  | nil => simp [extend]
  | cons a w ih =>
    rw [extend,ih,Pin.size,Pin.size,List.length_cons]
    omega

omit [DecidableEq Q] [DecidableEq A] in
theorem word_size (w : List A) : Pin.size (word M w) = 2 * w.length + 1 := by
  rw [word,extend_size,Pin.size,Nat.add_comm]

theorem binary_size (w : List A) :
    Binary.nodes (Pin.word (fixed M qs as p z) (word M w)) ≤
      (2 * w.length + 1) * Pin.coefficient (fixed M qs as p z).augment.alphabet := by
  rw [← word_size M w]
  exact Pin.linear ..

end JCA.StackLog
