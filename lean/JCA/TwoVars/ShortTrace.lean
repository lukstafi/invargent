import JCA.TwoVars.ShortTape

namespace JCA.TwoVars.Short
open Chains TwoRigid Stacks

variable {Q A : Type} (M : List (Edge Q A)) (z : Config Q A)
  (qs : Binary.Cover Q) (as : Binary.Cover A) [DecidableEq A]
  {i : Hue} {u v : Value M}

local notation "P" => spec M z qs as

/-- The first image is pure by its prescribed configuration. The
    second is pure because it is also the next column's first image.
    Their hue difference fixes every leaf choice. -/
theorem transition {x : Config Q A} (h : (P).TestTree false u (.block i .step))
    (pre : Linked P u (dst false (paint M i (StackLog.record M x))))
    (post : Linked P u v) (sharedHue : Painted M (next i) v) :
    ∃ y, Step M x y ∧ v = dst false (paint M (next i) (StackLog.record M y)) := by
  obtain ⟨r,rfl⟩ := shared (block M z qs as h post) sharedHue
  obtain ⟨w,rfl,k⟩ := source h pre
  obtain ⟨t,rfl,test⟩ := recover_block M qs as (s := w) (i := i) (k := .step) k
  have left := (picks_iff P _ _).mp pre
  have right := (picks_iff P _ _).mp post
  have a := force M z P rfl i t left false ((over_paint ..).mpr rfl)
  have b := force M z P rfl i t right true ((over_paint ..).mpr rfl)
  have ok := StackLog.sound M z t
  rw [test,StackLog.Meaning] at ok
  obtain ⟨p,q,move,e,f⟩ := ok
  obtain rfl : x = p := StackLog.record_inj M ((paint_inj M a).trans e)
  rw [f] at b
  exact ⟨q,move,congrArg (dst false) b⟩

theorem sound {x : Config Q A} (h : (P).TestTree false u (.tape i))
    (pre : Linked P u (.fork (dst false (paint M i (StackLog.record M x))) v))
    (post : Linked P u v) : Stacks.Run M x z := by
  induction u generalizing i x v with
  | leaf c =>
    have eq := terminal M z qs as c h pre
    obtain rfl := StackLog.record_inj M (paint_inj M (Five.dst_inj eq))
    exact .refl _
  | fork l r _ ih =>
    obtain ⟨a,b⟩ := link_fork pre
    obtain ⟨u,w,rfl,p,q⟩ := expose M z qs as h b post
    obtain ⟨head,tail⟩ := cell M z qs as h
    obtain ⟨y,m,e⟩ := transition M z qs as head a p (first M z qs as tail b)
    rw [e] at b
    exact .cons m (ih tail b q)

end JCA.TwoVars.Short
