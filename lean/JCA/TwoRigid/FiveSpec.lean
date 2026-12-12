import JCA.TwoRigid.FiveJoint

namespace JCA.TwoRigid.Five
open Chains Spec
variable {C S : Type} {b : Bool}

theorem src_inj {x y : Data C} (h : (src x : Raw C S) = src y) : x = y := by
  induction x generalizing y with
  | leaf c => cases y <;> cases h; rfl
  | fork l r ih jh =>
    cases y with
    | leaf => cases h
    | fork a d =>
      obtain ⟨u,v⟩ := Data.fork.inj h
      rw [ih u,jh v]

theorem dst_inj {x y : Data C} (h : (dst b x : Raw C S) = dst b y) : x = y := by
  induction x generalizing y with
  | leaf c => cases y <;> cases h; rfl
  | fork l r ih jh =>
    cases y with
    | leaf => cases h
    | fork a d =>
      obtain ⟨u,v⟩ := Data.fork.inj h
      rw [ih u,jh v]

variable (P : Spec C S) (x : Data C)

def target (b : Bool) (v : Raw C S) : Raw C S :=
  .fork (if b then v else .fork (dst b x) v) v

theorem target_plain {v : Raw C S} (h : PlainTree b false v) :
    PlainTree b false (target x b v) := by
  cases b
  · exact .node (.node (plain_dst ..) h) h
  · exact .node h h

theorem target_dst (b : Bool) (u : Data C) :
    (target x b (dst b u) : Raw C S) = dst b (shape x b u) := by
  cases b <;> rfl

theorem target_split {v : Raw C S} {w : Data C} (h : target x b v = dst b w) :
    ∃ u, w = shape x b u := by
  cases w with
  | leaf => cases h
  | fork l r =>
    obtain rfl : v = dst b r := (Data.fork.inj h).2
    rw [target_dst] at h
    exact ⟨r,(dst_inj h).symm⟩

/-- A check, two emitters and two tails are enough. Each permitted
    literal on one reading violates a restriction on the other. -/
structure Valid (c : Raw C S) (e v : Bool → Raw C S) : Prop where
  check : P.read true c = .leaf (.check false P.accept)
  tail : ∀ b, P.read false (v b) = .leaf (.ok b false)
  source : ∀ b, P.read false (e b) = P.read false c
  image : ∀ b, P.read true (e b) = P.read true (target x b (v b))

theorem normalize_target {v : Raw C S} (h : PlainTree b false (P.read true v)) :
    P.read true (target x b v) = target x b (P.read true v) := by
  cases b with
  | false =>
    change P.read true (.fork (.fork (dst false x) v) v) = _
    rw [Spec.read,Spec.read,P.read_dst]
    cases x <;> rfl
  | true => exact h.free _ _

theorem extract {c : Raw C S} {e v : Bool → Raw C S} (h : Valid P x c e v) :
    P.Fits x := by
  have t := test_read c h.check
  have one (d : Bool) : ∃ w, P.read false c = src w ∧ P.machine.eval w = P.accept ∧
      ∃ u, P.project d w = shape x d u := by
    have p := plain_read (v d) (h.tail d)
    obtain ⟨w,a,s,r⟩ := linked t (target_plain x p)
      ⟨e d,h.source d,(h.image d).trans (normalize_target P x p)⟩
    exact ⟨w,a,s,target_split x r⟩
  obtain ⟨w,a,s,_⟩ := one false
  refine ⟨w,s,fun d => ?_⟩
  obtain ⟨u,k,_,p⟩ := one d
  rw [src_inj (a.symm.trans k)]
  exact p

theorem build (h : P.Fits x) : ∃ c e v, Valid P x c e v := by
  obtain ⟨t,a,k⟩ := h
  obtain ⟨u,w⟩ := Classical.skolem.mp k
  obtain ⟨c,l,r⟩ := ((P.test_iff (src t) _).mpr ⟨t,rfl,a⟩) false
  obtain ⟨v,hv⟩ := Classical.skolem.mp (fun d =>
    ((P.plain_iff d (dst d (u d))).mpr ⟨_,rfl⟩) false)
  refine ⟨c,fun d => inject (.emit d) t,v,r,fun d => (hv d).1,?_,?_⟩
  · exact fun d => (P.read_emit d t).1.trans l.symm
  · intro d
    have p := plain_read (v d) (hv d).1
    rw [normalize_target P x p,(hv d).2,target_dst,← w d]
    exact (P.read_emit d t).2

end JCA.TwoRigid.Five
