import JCA.BinaryCode.Endpoints
import JCA.BinaryCode.Read

namespace JCA.BinaryCode.Code
open RationalReplay

variable {S X Q : Type} {r : S → Nat} (K : Code r)

theorem decode_term (v : X → B) (p : Pattern r X) :
    K.decode (Rational.eval v (K.term p)) = Rational.eval (K.decode ∘ v) p := by
  induction p with
  | hole => rfl
  | node f args ih =>
    rw [eval_ctors,decode_node,Rational.eval]
    exact congrArg _ (funext ih)

theorem row (l u : Q → Pin r X) (C : Constraint r (Q ⊕ X)) {v : X → B}
    (h : Row (K.side l u) (K.out l C) v) :
    Row l C (K.decode ∘ v) := by
  rw [out_iff] at h
  apply (inline_iff _ _ _).mp
  intro e mem
  have eq := h _ (List.mem_map.mpr ⟨e,mem,rfl⟩)
  rw [← K.decode_term, ← K.decode_term]
  exact congrArg _ eq

/-- The stop side determines the shared starting position. -/
def mode (p q : Pin r X) := if K.stop p.head then K.tag p.head else K.tag q.head

theorem mode_lt (p q : Pin r X) : K.mode p q < K.size := by
  unfold mode
  split <;> exact K.small _

theorem mode_swap {p q : Pin r X} (opp : K.stop p.head ≠ K.stop q.head) :
    K.mode p q = K.mode q p := by
  cases a : K.stop p.head <;> cases b : K.stop q.head <;> simp_all [mode]

theorem scan_hit (p q : Pin r X) (v : X → B) :
    render K.decode (K.scan (K.mode p q) (K.size - K.mode p q) ((K.pin p q).val v)) =
      p.val (K.decode ∘ v) := by
  rw [pin_val,endpoint,mode]
  split
  · rename_i h
    rw [scan_atom _ _ _ (Nat.add_sub_of_le (Nat.le_of_lt (K.small _))), K.fallback_tag h]
    exact render_leaf _ _ _ _
  · rw [scan_body]
    unfold render Pin.val
    exact congrArg _ (funext fun i => K.decode_term v (p.args i))

theorem scan_miss (p q : Pin r X) (v : X → B) {k n : Nat} (endAt : k+n = K.size)
    (miss : k ≠ K.mode p q) : K.scan k n ((K.pin p q).val v) = K.fallback k := by
  cases e : K.stop p.head with
  | true =>
    rw [K.pinned_stop p q e]
    exact K.scan_atom _ _ endAt
  | false =>
    obtain ⟨t,h⟩ := K.pinned_layer p q e v
    rw [h]
    simp only [mode,e,Bool.false_eq_true,if_false] at miss
    cases n with
    | zero =>
      have eq : k = K.size := endAt
      simp [scan,readBody,eq]
    | succ => simp [scan,miss]

theorem mode_eq {p q s t : Pin r X} {v w : X → B}
    (opp : K.stop p.head ≠ K.stop q.head)
    (other : K.stop s.head ≠ K.stop t.head)
    (left : (K.pin p q).val v = (K.pin s t).val v)
    (right : (K.pin q p).val w = (K.pin t s).val w) :
    K.mode p q = K.mode s t := by
  cases h : K.stop p.head with
  | false =>
    obtain ⟨f,eq⟩ := K.pin_layer_eq h left
    simp [mode,h,f,eq]
  | true =>
    have b : K.stop q.head = false := by
      cases b : K.stop q.head with
      | false => rfl
      | true => exact (opp (h.trans b.symm)).elim
    obtain ⟨f,eq⟩ := K.pin_layer_eq b right
    rw [K.mode_swap opp, K.mode_swap other]
    simp [mode,b,f,eq]

theorem recover {p q s t : Pin r X} {v : X → B}
    (same : K.mode p q = K.mode s t)
    (left : (K.pin p q).val v = (K.pin s t).val v) :
    p.val (K.decode ∘ v) = s.val (K.decode ∘ v) := by
  rw [← K.scan_hit p q,← K.scan_hit s t,same,left]

/-- No two encoded ports can alias at both observations, including
    observations whose arguments are malformed or cyclic encodings. -/
theorem separate {l u : Q → Pin r X}
    (opp : ∀ q, K.stop (l q).head ≠ K.stop (u q).head)
    (sep : ∀ v w i j, ports l v i = ports l v j → ports u w i = ports u w j → i = j)
    (v w : X → B) (i j : Q)
    (left : ports (K.side l u) v i = ports (K.side l u) v j)
    (right : ports (K.side u l) w i = ports (K.side u l) w j) : i = j := by
  have eq := K.mode_eq (opp i) (opp j) left right
  have rev := (K.mode_swap (opp i)).symm.trans (eq.trans (K.mode_swap (opp j)))
  exact sep (K.decode ∘ v) (K.decode ∘ w) i j (K.recover eq left) (K.recover rev right)

end JCA.BinaryCode.Code
