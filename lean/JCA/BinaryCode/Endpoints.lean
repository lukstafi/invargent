import JCA.BinaryCode.Eval
import JCA.BinaryCode.Parse.Label

namespace JCA.BinaryCode.Code
open RationalReplay Parse

variable {S X Q : Type} {r : S → Nat} (K : Code r)

theorem pinned_stop (p q : Pin r X) (h : K.stop p.head = true) (v : X → B) :
    (K.pin p q).val v = bin.atom := by
  simp only [pin_val,endpoint,h,if_true]

theorem pinned_layer (p q : Pin r X) (h : K.stop p.head = false) (v : X → B) :
    ∃ t, (K.pin p q).val v = bin.layer (K.tag q.head) t := by
  rw [pin_val,endpoint,if_neg (Bool.not_eq_true _ |>.mpr h)]
  have count : K.size - K.tag q.head = (K.size - (K.tag q.head + 1))+1 := by
    have := K.small q.head
    omega
  rw [count,Ops.wrap]
  exact ⟨_,rfl⟩

variable {l u : Q → Pin r X}

theorem heads (opp : ∀ q, K.stop (l q).head ≠ K.stop (u q).head) (q : Q) :
    (K.side l u q).head ≠ (K.side u l q).head := by
  simp [side,head,opp q]

theorem safe (opp : ∀ q, K.stop (l q).head ≠ K.stop (u q).head)
    (v w : X → B) : Safe (ports (K.side l u) v) (ports (K.side u l) w) := by
  intro q
  have ne := opp q
  cases h : K.stop (l q).head <;> cases k : K.stop (u q).head
  · exact (ne (h.trans k.symm)).elim
  · obtain ⟨t,e⟩ := K.pinned_layer (l q) (u q) h v
    exact .inr ⟨K.pinned_stop (u q) (l q) k w,_,t,e⟩
  · obtain ⟨t,e⟩ := K.pinned_layer (u q) (l q) k w
    exact .inl ⟨K.pinned_stop (l q) (u q) h v,_,t,e⟩
  · exact (ne (h.trans k.symm)).elim

theorem layer_inj {i j : Nat} {x y : B} (eq : bin.layer i x = bin.layer j y) : i = j := by
  have same := (fork_inj (fork_inj (fork_inj (fork_inj eq).2).1).1).2
  exact (label_iff i j).mp (same ▸ (label_iff i i).mpr rfl)

theorem pin_layer_eq {p q s t : Pin r X} {v : X → B}
    (h : K.stop p.head = false) (eq : (K.pin p q).val v = (K.pin s t).val v) :
    K.stop s.head = false ∧ K.tag q.head = K.tag t.head := by
  obtain ⟨x,a⟩ := K.pinned_layer p q h v
  cases g : K.stop s.head with
  | true =>
    rw [K.pinned_stop s t g v,a] at eq
    exact (atom_ne _ _ eq.symm).elim
  | false =>
    obtain ⟨y,b⟩ := K.pinned_layer s t g v
    rw [a,b] at eq
    exact ⟨rfl,layer_inj eq⟩

end JCA.BinaryCode.Code
