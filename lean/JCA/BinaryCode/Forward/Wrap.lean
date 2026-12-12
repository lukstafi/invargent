import JCA.BinaryCode.Forward.Encode

namespace JCA.BinaryCode.Code
open RationalReplay

variable {S Q X : Type} {r : S → Nat} (K : Code r)

private theorem wrap_compose (k m n : Nat) (t : B) :
    bin.wrap k m (bin.wrap (k + m) n t) = bin.wrap k (m+n) t := by
  induction m generalizing k with
  | zero => simp [Ops.wrap]
  | succ m ih =>
    rw [Nat.succ_add,Ops.wrap,Ops.wrap,show k + m.succ = k+1+m by omega,ih]

/-- Restore exactly the part of a binary pin above its editable atom. -/
theorem restore (p q : Pin r X) (v : X → Rational.Tree r) :
    K.encode (p.val v) =
      bin.wrap 0 (if K.stop p.head then K.tag p.head else K.tag q.head)
        ((K.pin p q).val (K.encode ∘ v)) := by
  rw [pin_val,Pin.val,encode_node]
  simp only [node,endpoint,eval_encode]
  split
  · rfl
  · have bound := Nat.le_of_lt (K.small q.head)
    have eq (t : B) : bin.wrap 0 (K.tag q.head)
        (bin.wrap (K.tag q.head) (K.size - K.tag q.head) t) = bin.wrap 0 K.size t := by
      simpa only [Nat.zero_add,Nat.add_sub_of_le bound] using
        wrap_compose 0 (K.tag q.head) (K.size - K.tag q.head) t
    exact (eq _).symm

section
variable {l u : Q → B}

private theorem fork_pair {x y a b : B}
    (hx : GeneratedF l u x y) (ha : GeneratedF l u a b) :
    GeneratedF l u (bin.fork x a) (bin.fork y b) := by
  simp only [bin]
  apply GeneratedF.node
  intro i
  split <;> assumption

private theorem same_atom : GeneratedF l u bin.atom bin.atom := by
  simp only [bin]
  apply GeneratedF.node
  intro i
  exact nomatch i

private theorem same_label (n : Nat) : GeneratedF l u (bin.label n) (bin.label n) := by
  induction n with
  | zero => exact fork_pair same_atom same_atom
  | succ n ih => exact fork_pair same_atom ih

private theorem wrap_pair {x y : B} (k n : Nat) (h : GeneratedF l u x y) :
    GeneratedF l u (bin.wrap k n x) (bin.wrap k n y) := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih =>
    exact fork_pair (same_label 0)
      (fork_pair (fork_pair (fork_pair same_atom (same_label k)) same_atom) (ih (k+1)))

end

/-- Both sides of a source port have the same number of outer wrappers
    before the binary slot. The stop side determines this number. -/
theorem encode_slot (l u : Q → Pin r X) (v w : X → Rational.Tree r)
    (q : Q) (opp : K.stop (l q).head ≠ K.stop (u q).head) :
    GeneratedF (ports (K.side l u) (K.encode ∘ v)) (ports (K.side u l) (K.encode ∘ w))
      (K.encode (ports l v q)) (K.encode (ports u w q)) := by
  have same : (if K.stop (l q).head then K.tag (l q).head else K.tag (u q).head) =
      (if K.stop (u q).head then K.tag (u q).head else K.tag (l q).head) := by
    cases eq : K.stop (l q).head <;> cases eq' : K.stop (u q).head <;> simp_all
  unfold ports
  rw [K.restore (l q) (u q),K.restore (u q) (l q),same]
  exact wrap_pair _ _ (.slot q)

end JCA.BinaryCode.Code
