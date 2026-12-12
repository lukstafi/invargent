import JCA.FixedAlias.Marker

namespace JCA.FixedAlias
open Chains TwoRigid TwoVars.ShortLean
open TinyRigid (Bin Query)
variable {C S : Type} (P : Spec C S)

variable (h w : Raw C S)

def Agrees (l r : Reading C S) :=
  l.tag = r.tag ∧ Equates (rules P true) (assign h w l.tree) (assign h w r.tree)

theorem join_agrees {l r u v : Reading C S}
    (x : Agrees P h w l u) (y : Agrees P h w r v) :
    Agrees P h w (join P l r) (join P u v) := by
  rcases l with ⟨a,_⟩
  rcases u with ⟨c,_⟩
  rcases r with ⟨d,_⟩
  rcases v with ⟨e,_⟩
  have i : a = c := x.1
  have j : d = e := y.1
  subst c e
  cases a <;> cases d <;> refine ⟨rfl,?_⟩ <;> first | exact .refl _ | exact .fork x.2 y.2

variable [DecidableEq C] [DecidableEq S]

variable (hh : assign h w h = h) (ww : assign h w w = w)
include hh ww

theorem projected {s t : Bin} (m : Equates (move P h w true) s t) :
    Agrees P h w (read P s) (read P t) := by
  induction m with
  | refl => exact ⟨rfl,.refl _⟩
  | hyp e mem =>
    rw [move,List.mem_cons,List.mem_cons] at mem
    rcases mem with rfl|rfl|k
    · simp only [← mark_input P,decode]
      refine ⟨rfl,?_⟩
      change Equates _ w (assign h w w)
      rw [ww]; exact .refl _
    · simp only [← mark_header P,decode]
      refine ⟨rfl,?_⟩
      change Equates _ h (assign h w h)
      rw [hh]; exact .refl _
    · obtain ⟨e,m,rfl⟩ := List.mem_map.mp k
      simp only [decode]
      exact ⟨rfl,preserve P h w true (.hyp e m)⟩
  | symm _ ih => exact ⟨ih.1.symm,.symm ih.2⟩
  | trans _ _ l r => exact ⟨l.1.trans r.1,.trans l.2 r.2⟩
  | fork _ _ l r => exact join_agrees P h w l r

theorem fixed_goals : Query (move P h w) K G ↔ Query (rules P) h w := by
  constructor
  · rintro ⟨x,y,l,r⟩
    have i := preserve P h w false (reflect P (b := false) l).2
    have j := (projected P h w hh ww r).2
    rw [duplicate] at i
    rw [← mark_header P,← mark_input P,prepend,prepend] at j
    exact ⟨_,_,i,j⟩
  · rintro ⟨x,y,l,r⟩
    have hh : Equates (move P h w true) K (code P h) :=
      .hyp (K,code P h) (.tail _ (.head _))
    have ww : Equates (move P h w true) G (code P w) :=
      .hyp (G,code P w) (.head _)
    exact ⟨code P x,code P y,forward P l,.trans (more P h w (forward P r))
      (.fork (.symm hh) (.fork (.symm ww) (.refl _)))⟩

end JCA.FixedAlias
