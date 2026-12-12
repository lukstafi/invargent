import JCA.Designated.TwoCalls

namespace JCA.Designated.Tracks
open Raw

variable {S X B : Type} {rank : S → Nat}
    {R : Bool → Rules rank} (allow : Key rank B → Prop) [DecidablePred allow]

/-- Collapse every unused marker to a single junk constant.
    The other symbols are indexed just by letters, tests and colours. -/
def scrub : Raw rank B → Raw rank B
  | .ink c => ink c
  | .mark c d k => if allow ⟨c,d,k⟩ then mark c d k else junk
  | .ctor g a xs => ctor g (scrub a) (fun i => scrub (xs i))
  | .cell b u x z => cell b (scrub u) (scrub x) (scrub z)
  | .stop b c => stop b c
  | .junk => junk

def trim {Y : Type} : Body rank B Y → Body rank B Y
  | .quote u => .quote (scrub allow u)
  | .port x => .port x
  | .ctor g t xs => .ctor g (trim t) (fun i => trim (xs i))
  | .cell b u x z => .cell b (trim u) (trim x) (trim z)

theorem fixed (x : Raw rank B) : scrub allow (scrub allow x) = scrub allow x := by
  induction x with
  | mark c d k => by_cases h : allow ⟨c,d,k⟩ <;> simp [scrub,h]
  | ctor g a xs h ih =>
    rw [scrub,scrub,h]; exact congrArg _ (funext ih)
  | cell b a x z h i j => rw [scrub,scrub,h,i,j]
  | _ => rfl

theorem trim_fixed {Y : Type} (x : Body rank B Y) : trim allow (trim allow x) = trim allow x := by
  induction x with
  | quote => rw [trim,trim,fixed]
  | ctor g a xs h ih =>
    rw [trim,trim,h]; exact congrArg _ (funext ih)
  | cell b a x z h i j => rw [trim,trim,h,i,j]
  | port => rfl

theorem eval_trim {Y : Type} {v w : Y → Raw rank B}
    (eq : ∀ y, scrub allow (v y) = w y) (p : Body rank B Y) :
    readAt w (trim allow p) = scrub allow (readAt v p) := by
  induction p with
  | quote => rfl
  | port x => exact (eq x).symm
  | ctor g a xs h ih =>
    rw [trim,readAt,readAt,scrub,h]; exact congrArg _ (funext ih)
  | cell b a x z h i j => rw [trim,readAt,readAt,scrub,h,i,j]

theorem scrub_paint (c) (x : Tree rank) : scrub allow (paint c x) = paint c x := by
  induction x with
  | node g args ih =>
    rw [paint,scrub]
    exact congrArg (ctor g (ink c)) (funext ih)

theorem scrub_left {goal out : B → Shade → Raw rank B}
    (eq : ∀ b c, scrub allow (goal b c) = out b c) (s : Slot R B) :
    scrub allow (left goal s) = left out s := by
  rcases s with ⟨⟨⟨c,d,key⟩,h⟩,i⟩
  cases key <;> cases i <;> simp [left,ends,finish,scrub,scrub_paint,eq]

def Trimmed (R : Bool → Rules rank) (goal : B → Shade → Raw rank B) (s t : Raw rank B) :=
  ∃ p q : Body rank B (Slot R B), trim allow p = p ∧ trim allow q = q ∧
    readAt (left goal) p = s ∧ readAt (left goal) q = t ∧ readAt right p = readAt right q

theorem scrub_compare (enough : ∀ k, Enabled R k → allow k)
    {goal out : B → Shade → Raw rank B} (eq : ∀ b c, scrub allow (goal b c) = out b c)
    {s t} (h : Compares R goal s t) : Trimmed allow R out (scrub allow s) (scrub allow t) := by
  obtain ⟨p,q,rfl,rfl,same⟩ := h
  have e (s : Slot R B) : scrub allow (right s) = right s := by
    rw [right,scrub,if_pos (enough _ s.1.property)]
  exact ⟨trim allow p,trim allow q,trim_fixed ..,trim_fixed ..,
    eval_trim allow (scrub_left allow eq) _,eval_trim allow (scrub_left allow eq) _,
    (eval_trim allow e p).trans ((congrArg _ same).trans (eval_trim allow e q).symm)⟩

theorem lift_trimmed {goal : B → Shade → Raw rank B} {s t}
    (h : Trimmed allow R goal s t) : Compares R goal s t :=
  let ⟨p,q,_,_,hit⟩ := h
  ⟨p,q,hit⟩

end JCA.Designated.Tracks
