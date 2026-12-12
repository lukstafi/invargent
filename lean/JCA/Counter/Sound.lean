import JCA.Counter.Meaning

namespace JCA.Counter
variable {S : Type}

open Chains
variable (M : List (Edge S)) (z : Config S)

theorem raise {m : Move} {x y : Nat} (h : m.Step x y) (hn : m ≠ .zero) :
    m.Step (x+1) (y+1) := by
  cases m <;> simp_all [Move.Step]

set_option maxHeartbeats 800000 in
theorem join {s t u v : Log M} {i j : Kind M}
    (l : Meaning M z s t i) (r : Meaning M z u v j) :
    Meaning M z (.fork s u) (.fork t v) (combine M i j) := by
  cases i <;> cases j <;> simp only [combine] <;> simp only [Meaning] at l r <;> try exact True.intro
  · rw [Meaning,l.1,l.2,r.1,r.2]
  · rw [Meaning,l.1,l.2,r]
  · split
    · exact True.intro
    · next h =>
      obtain ⟨a,b,k,rfl,rfl⟩ := r
      rw [Meaning,l.1,l.2]
      exact ⟨a+1,b+1,raise k h,rfl,rfl⟩
  · rw [Meaning,l,r.1,r.2]
  · rw [Meaning,l,r]
  · split
    · next h =>
      obtain ⟨a,b,k,rfl,rfl⟩ := r
      exact l a b (h.symm ▸ k)
    · exact True.intro
  · split
    · next h =>
      obtain ⟨a,b,k,rfl,rfl⟩ := r
      exact l a b (h.symm ▸ k)
    · exact True.intro
  · split
    · next h =>
      obtain ⟨a,b,k,rfl,rfl⟩ := r
      exact l a b (h.symm ▸ k)
    · exact True.intro
  · exact align M z l r

theorem sound (t : Log M) :
    Meaning M z (read M z false t) (read M z true t) (scan M t) := by
  induction t with
  | leaf t => exact single M z t
  | fork l r a b => exact join M z a b

theorem accept {i j : Kind M} :
    combine M i j = .accept ↔ i = .trace ∧ j = .raw := by
  cases i <;> cases j <;> simp [combine] <;> split <;> simp

theorem recover (x : Config S) (t u : Log M)
    (legal : scan M (.fork t u) = .accept)
    (first : read M z false t = .fork (record M x) (read M z false u))
    (last : read M z true t = read M z true u) :
    Run M x z := by
  obtain ⟨a,b⟩ := (accept M).mp legal
  have l := sound M z t
  have r := sound M z u
  rw [a,Meaning] at l
  rw [b,Meaning] at r
  exact l x (by rw [first,r,last])

end JCA.Counter
