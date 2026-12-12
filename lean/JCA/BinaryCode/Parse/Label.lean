import JCA.BinaryCode.Parse.Spine

namespace JCA.BinaryCode
open RationalReplay Parse

variable {Q : Type} {l r : Q → B} {x y : B}

/-- A tag of index n contains n+1 rightward forks. At the leaves
    accept any tree with a finite even left spine. -/
def labelAt : Nat → B → Prop
  | 0, t => ∃ a b, t = bin.fork a b ∧ Even a ∧ Even b
  | n+1, t => ∃ a b, t = bin.fork a b ∧ Even a ∧ labelAt n b

namespace Parse

theorem fork_eq_iff {a b c d : B} :
    bin.fork a b = bin.fork c d ↔ a = c ∧ b = d :=
  ⟨fork_inj,fun ⟨e,f⟩ => by rw [e,f]⟩

theorem read_zero (a b : B) : labelAt 0 (bin.fork a b) ↔ Even a ∧ Even b := by
  constructor
  · rintro ⟨c,d,h,left,right⟩
    rw [(fork_inj h).1,(fork_inj h).2]
    exact ⟨left,right⟩
  · exact fun ⟨l,r⟩ => ⟨a,b,rfl,l,r⟩

theorem read_succ (n : Nat) (a b : B) :
    labelAt (n+1) (bin.fork a b) ↔ Even a ∧ labelAt n b := by
  constructor
  · rintro ⟨c,d,h,left,right⟩
    rw [(fork_inj h).1,(fork_inj h).2]
    exact ⟨left,right⟩
  · exact fun ⟨l,r⟩ => ⟨a,b,rfl,l,r⟩

theorem label_step (ok : Safe l r) (h : Generated l r x y) (n : Nat) :
    labelAt n x → labelAt n y := by
  induction n generalizing x y with
  | zero =>
    rintro ⟨a,b,rfl,ha,hb⟩
    obtain ⟨c,d,rfl,left,right⟩ := pass ok h (no_layer ha)
    exact ⟨c,d,rfl,even_sync ok left ha,even_sync ok right hb⟩
  | succ n ih =>
    rintro ⟨a,b,rfl,ha,hb⟩
    obtain ⟨c,d,rfl,left,right⟩ := pass ok h (no_layer ha)
    exact ⟨c,d,rfl,even_sync ok left ha,ih right hb⟩

theorem label_odd (n : Nat) : ¬ Even (bin.label n) := by
  cases n <;> exact odd .atom

end Parse

theorem label_sync (ok : Safe l r) (h : Generated l r x y) (n : Nat) :
    labelAt n x ↔ labelAt n y :=
  ⟨label_step ok h n,label_step ok.swap (reverse h) n⟩

@[simp] theorem label_atom (n : Nat) : ¬ labelAt n bin.atom := by
  cases n <;> rintro ⟨a,b,e,_⟩ <;> exact atom_ne _ _ e

@[simp] theorem label_layer (n k : Nat) (t : B) : ¬ labelAt n (bin.layer k t) := by
  cases n
  · exact fun h => label_odd _ ((read_zero _ _).mp h).1
  · exact fun h => label_odd _ ((read_succ _ _ _).mp h).1

@[simp] theorem label_iff (n m : Nat) : labelAt n (bin.label m) ↔ n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact iff_of_true ⟨_,_,rfl,.atom,.atom⟩ rfl
    | succ m =>
      rw [Ops.label,read_zero]
      simp [label_odd]
  | succ n ih =>
    cases m with
    | zero => rw [Ops.label,read_succ]; simp
    | succ m =>
      rw [Ops.label,read_succ,ih]
      simp [Even.atom]

end JCA.BinaryCode
