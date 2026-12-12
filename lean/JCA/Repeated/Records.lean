import JCA.Repeated.Machine

namespace JCA.Repeated.Machine
open History History.T

variable {Q : Type} (M : Machine Q)

def counter (a : Act) : Nat → T M.G
  | 0 => atom (.tip a)
  | n+1 => pair (atom .tick) (counter a n)

def entry (i : Fin M.code.length) (n m : Nat) : T M.G :=
  let c := M.code.get i
  pair (pair (atom (.event i)) (M.counter c.left n)) (M.counter c.right m)

abbrev check (t : T M.G) := t.fold M.glyph M.combine

theorem counter_ok (a : Act) (n : Nat) (ok : a.Allows n) :
    M.check (M.counter a n) = .count a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have ne : a ≠ .zero := fun e => Nat.succ_ne_zero n (ok e)
    have h := ih (fun e => (ne e).elim)
    unfold check at *
    rw [counter,fold,h,fold,glyph,combine,if_neg ne]

theorem entry_ok (i : Fin M.code.length) (n m : Nat) (ok : (M.code.get i).Enabled n m) :
    M.check (M.entry i n m) = .move := by
  have p := M.counter_ok _ _ ok.1
  have q := M.counter_ok _ _ ok.2
  unfold check at *
  simp only [entry,fold,p,q,glyph,combine,if_pos]

theorem counter_image (side : Bool) (a : Act) (n : Nat) :
    (M.counter a n).bind (M.image side) = tally (n + a.extra side) := by
  induction n with
  | zero => rw [counter,bind_atom,image,Nat.zero_add]
  | succ n ih =>
    rw [counter,bind_pair,ih,Nat.succ_add,tally]
    rfl

theorem entry_image (side : Bool) (i : Fin M.code.length) (n m : Nat) :
    (M.entry i n m).bind (M.image side) =
      showConfig ((M.code.get i).atSide n m side) := by
  simp only [entry,bind_pair,counter_image]
  rfl

theorem encode {initial : Config Q} (run : M.Runs initial) :
    M.diagram.Shift (showConfig initial) := by
  induction run with
  | done => exact ⟨atom .last,rfl,rfl⟩
  | @step c n m mem ok _ ih =>
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
    subst c
    obtain ⟨tail,accepted,shift⟩ := ih
    refine ⟨pair (M.entry i n m) tail,?_,?_⟩
    · change M.combine (M.check (M.entry i n m)) (M.check tail) = .list
      rw [M.entry_ok i n m ok,show M.check tail = .list from accepted]
      rfl
    · simp only [diagram,bind_pair,entry_image] at shift ⊢
      rw [shift]

end JCA.Repeated.Machine
