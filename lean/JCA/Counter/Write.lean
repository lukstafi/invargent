import JCA.Counter.Parser

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S)) (z : Config S)

def column (m : Move) : Nat → Log M
  | 0 => .leaf (.move m)
  | n+1 => .fork (.leaf .zero) (column m n)

theorem column_scan {m : Move} (h : m ≠ .zero) (n : Nat) :
    scan M (column M m n) = .count m := by
  induction n with
  | zero => rfl
  | succ n ih => simp [column,scan,ih,leaf,combine,h]

theorem column_read (m : Move) (b : Bool) (a : Nat) (h : image M z b (.move m) = num M a)
    (n : Nat) : read M z b (column M m n) = num M (a+n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [column,read,ih,← Nat.add_assoc,num]
    rfl

theorem emit_column {m : Move} {a b : Nat} (h : m.Step a b) :
    ∃ t, scan M t = .count m ∧ read M z false t = num M a ∧ read M z true t = num M b := by
  cases m with
  | stay =>
    change b = a at h
    subst b
    exact ⟨column M .stay a,column_scan M (by decide) _,
      (column_read M z .stay false 0 rfl a).trans (by rw [Nat.zero_add]),
      (column_read M z .stay true 0 rfl a).trans (by rw [Nat.zero_add])⟩
  | inc =>
    change b = a+1 at h
    subst b
    exact ⟨column M .inc a,column_scan M (by decide) _,
      (column_read M z .inc false 0 rfl a).trans (by rw [Nat.zero_add]),
      (column_read M z .inc true 1 rfl a).trans (by rw [Nat.add_comm])⟩
  | dec =>
    change a = b+1 at h
    subst a
    exact ⟨column M .dec b,column_scan M (by decide) _,
      (column_read M z .dec false 1 rfl b).trans (by rw [Nat.add_comm]),
      (column_read M z .dec true 0 rfl b).trans (by rw [Nat.zero_add])⟩
  | zero =>
    obtain ⟨rfl,rfl⟩ := (show a = 0 ∧ b = 0 from h)
    exact ⟨.leaf (.move .zero),rfl,rfl,rfl⟩

theorem emit_step {x y : Config S} (h : Step M x y) :
    ∃ t, scan M t = .step ∧ read M z false t = record M x ∧ read M z true t = record M y := by
  obtain ⟨e,mem,hx,hy,ha,hb,hc⟩ := h
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  obtain ⟨a,pa,la,ra⟩ := emit_column M z ha
  obtain ⟨b,pb,lb,rb⟩ := emit_column M z hb
  obtain ⟨c,pc,lc,rc⟩ := emit_column M z hc
  refine ⟨.fork (.fork (.fork (.leaf (.instruction i)) a) b) c,?_,?_,?_⟩
  · simp [scan,leaf,combine,pa,pb,pc]
  · simp [read,la,lb,lc,image,record,hx]
  · simp [read,ra,rb,rc,image,record,hy]

end JCA.Counter
