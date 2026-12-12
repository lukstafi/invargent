import JCA.Flow.Tape

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

open TwoVars (Hue next Linked picks_iff Aligned)
open TwoVars.Short (source link_fork)
variable (z : Data C) [DecidableEq S] {i : Hue} {u v : Value C S}
local notation "P" => spec D z

theorem transition {x : Data C} (h : (P).TestTree false u (.block i D.accept))
    (pre : Linked P u (dst false (paint i x)))
    (post : Linked P u v) (sharedHue : Painted (next i) v) :
    ∃ t, D.machine.eval t = D.accept ∧ x = D.project false t ∧
      v = dst false (paint (next i) (D.project true t)) := by
  obtain ⟨r,rfl⟩ := shared (block D z h post) sharedHue
  obtain ⟨w,rfl,k⟩ := source h pre
  obtain ⟨t,rfl,test⟩ := recover_block D (s := w) (i := i) (k := D.accept) k
  have left := (picks_iff P _ _).mp pre
  have right := (picks_iff P _ _).mp post
  have a := force D z P rfl false i left
  have b := force D z P rfl true i right
  rw [b]
  exact ⟨t,test,a,rfl⟩

theorem sound {x : Data C} (h : (P).TestTree false u (.tape i))
    (pre : Linked P u (.fork (dst false (paint i x)) v))
    (post : Linked P u v) : Run D x z := by
  induction u generalizing i x v with
  | leaf c =>
    have eq := terminal D z c h pre
    obtain rfl := paint_inj (Five.dst_inj eq)
    exact .refl _
  | fork l r _ ih =>
    obtain ⟨a,b⟩ := link_fork pre
    obtain ⟨u,w,rfl,p,q⟩ := expose D z h b post
    obtain ⟨head,tail⟩ := cell D z h
    obtain ⟨t,m,rfl,e⟩ := transition D z head a p (first D z tail b)
    rw [e] at b
    exact .cons t m (ih tail b q)

theorem realize {x : Data C} (h : Run D x z) (i : Hue) :
    ∃ s u, (parser D).eval s = .tape i ∧
      TwoVars.Picks P s (.fork (paint i x) u) ∧ TwoVars.Picks P s u := by
  induction h generalizing i with
  | refl x =>
    have l := TwoVars.Picks.leaf («P» := spec D x) false (.inr i)
    have r := TwoVars.Picks.leaf («P» := spec D x) true (.inr i)
    exact ⟨_,_,rfl,l,r⟩
  | @cons t y e _ ih =>
    obtain ⟨s,u,g,l,r⟩ := ih (next i)
    refine ⟨.fork (paint i t) s,_,?_,.fork (choose D y _ rfl false i t) l,
      .fork (choose D y _ rfl true i t) r⟩
    change combine D ((parser D).eval (paint i t)) ((parser D).eval s) = _
    rw [eval_paint,e,g,combine,if_pos ⟨rfl,rfl⟩]

theorem reach (x : Data C) :
    (∃ d, (TwoVars.ShortLean.system P (paint 0 x)).Solves d) ↔ Run D x z := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨_,_,t,l,r⟩ := (TwoVars.Short.links P _).mp ⟨d,TwoVars.ShortLean.sound _ _ h⟩
    exact sound D z (i := 0) t l r
  · intro h
    obtain ⟨s,u,g,l,r⟩ := realize D z h 0
    exact TwoVars.ShortLean.complete P _ ⟨s,u,g,l,r⟩

end JCA.Flow
