import JCA.StackLog.Meaning

namespace JCA.StackLog
open Chains Stacks
variable {Q A : Type}

variable (M : List (Edge Q A)) (z : Config Q A) [DecidableEq A]

set_option maxHeartbeats 800000 in
theorem combine {s t u v : Log M} {i j : Kind M}
    (l : Meaning M z s t i) (r : Meaning M z u v j) :
    Meaning M z (.fork s u) (.fork t v) (join M i j) := by
  cases i <;> cases j <;> simp only [join] <;> simp only [Meaning] at l r <;> try exact True.intro
  · rw [Meaning,l.1,l.2,r]
  · rename_i c m
    split
    · exact True.intro
    · next h =>
      obtain ⟨a,b,k,rfl,rfl⟩ := r
      rw [Meaning,l.1,l.2]
      exact ⟨_,_,preserve k h c,(word_snoc ..).symm,(word_snoc ..).symm⟩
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
  · exact align M z l r

theorem sound (t : Log M) :
    Meaning M z (read M z false t) (read M z true t) (parse M t) := by
  induction t with
  | leaf t => exact single M z t
  | fork l r a b => exact combine M z a b

def Valid (x : Config Q A) (t u : Log M) :=
  parse M (.fork t u) = .accept ∧
  read M z false t = .fork (record M x) (read M z false u) ∧
  read M z true t = read M z true u

theorem recover {x : Config Q A} {t u : Log M} (ok : Valid M z x t u) : Stacks.Run M x z := by
  obtain ⟨legal,first,last⟩ := ok
  obtain ⟨a,b⟩ := (accept_iff M t u).mp legal
  have l := sound M z t
  have r := sound M z u
  rw [a,Meaning] at l
  rw [b,Meaning] at r
  exact l x (by rw [first,r,last])

end JCA.StackLog
