import JCA.TwoRigid.Interface
import JCA.TwoRigid.Images
import JCA.TwoRigid.Twins

namespace JCA.TwoRigid.Five
open Chains Spec
variable {C S : Type} {P : Spec C S} {b : Bool} {u v : Raw C S} {s : S}

theorem test_split (h : P.TestTree false (left u v) s) :
    left u v = .fork u v ∧ ∃ i j, P.TestTree false u i ∧ P.TestTree false v j ∧
      P.machine.fork i j = s := by
  have eq : left u v = .fork u v := by
    unfold left at *
    split at *
    · split at *
      · cases h
      · rw [if_neg (by assumption)]
    · rfl
  rw [eq] at h
  cases h with
  | node l r => exact ⟨eq,_,_,l,r,rfl⟩

theorem plain_split (h : PlainTree b false (P.right u v)) :
    P.right u v = .fork u v ∧ PlainTree b false u ∧ PlainTree b false v := by
  have eq : P.right u v = .fork u v := by
    unfold Spec.right at *
    split at *
    · split at *
      · cases h
      · rw [if_neg (by assumption)]
    · rfl
  rw [eq] at h
  cases h with
  | node l r => exact ⟨eq,l,r⟩

theorem plain_colour {d : Bool} {x : Data C} (h : PlainTree (S := S) b false (dst d x)) :
    d = b := by
  induction x with
  | leaf c => cases h; rfl
  | fork l r ih =>
    cases h with
    | node a _ => exact ih a

/-- A single test permits precomputed check literals. A single tail
    permits ok literals. Neither kind of literal can survive a reading
    with both restrictions at once. -/
theorem joint (t : Raw C S) (l : P.TestTree false (P.read false t) s)
    (r : PlainTree b false (P.read true t)) :
    ∃ w : Data C, P.read false t = src w ∧ P.machine.eval w = s ∧
      P.read true t = dst b (P.project b w) := by
  induction t generalizing s with
  | leaf a =>
    cases a with
    | emit d c =>
      obtain rfl := plain_colour (d := d) (x := P.view d c) r
      cases l
      exact ⟨.leaf c,rfl,rfl,rfl⟩
    | check | input | test => cases r
    | _ => cases l
  | fork u v ih jh =>
    obtain ⟨e,i,j,a,c,rfl⟩ := test_split (P := P) (u := P.read false u)
      (v := P.read false v) l
    obtain ⟨f,g,h⟩ := plain_split (P := P) (u := P.read true u)
      (v := P.read true v) r
    obtain ⟨x,lx,sx,rx⟩ := ih a g
    obtain ⟨y,ly,sy,ry⟩ := jh c h
    refine ⟨.fork x y,?_,?_,?_⟩
    · exact e.trans (by rw [lx,ly]; rfl)
    · rw [TreeTest.Machine.eval,sx,sy]
    · exact f.trans (by rw [rx,ry]; rfl)

theorem linked {x y : Raw C S} (l : P.TestTree false x s)
    (r : PlainTree b false y) (h : P.Linked x y) :
    ∃ w : Data C, x = src w ∧ P.machine.eval w = s ∧ y = dst b (P.project b w) := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact joint t l r

end JCA.TwoRigid.Five
