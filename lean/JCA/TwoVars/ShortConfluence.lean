import JCA.TwoVars.ShortRewrite

namespace JCA.TwoVars.ShortLean
open Chains TwoRigid Stacks

variable {C S : Type} (P : Spec C S)

def leaf (side : Bool) : Symbol C S → Raw C S
  | .emit b c => if side then dst false (P.view b c) else test c
  | .test false c => if side then state (P.machine.leaf c) else test c
  | a => .leaf a

def join : Bool → Raw C S → Raw C S → Raw C S
  | true, .leaf (.check false s), .leaf (.check false t) => state (P.machine.fork s t)
  | _, l, r => .fork l r

def normal (side : Bool) : Raw C S → Raw C S
  | .leaf a => leaf P side a
  | .fork l r => join P side (normal side l) (normal side r)

theorem normal_dst (side : Bool) (t : Data C) :
    normal P side (dst false t) = dst false t := by
  induction t with
  | leaf => rfl
  | fork l r ih jh =>
    change join P side (normal P side (dst false l)) (normal P side (dst false r)) = _
    rw [ih,jh]
    cases side <;> cases l <;> rfl

variable {side : Bool} {s t : Raw C S}

theorem invariant (h : Equates (rules P side) s t) : normal P side s = normal P side t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | fork _ _ ih jh => rw [normal,normal,ih,jh]
  | hyp e m =>
    cases side with
    | false =>
      obtain ⟨c,b,rfl⟩ := (left_rules P e).mp m
      rfl
    | true =>
      rcases (right_rules P e).mp m with ⟨c,rfl|⟨b,rfl⟩⟩|⟨a,b,rfl⟩
      · rfl
      · exact (normal_dst P true _).symm
      · rfl

private theorem normalize_leaf (side : Bool) (a : Symbol C S) :
    ∃ n, Path (Rewrite (rules P side)) n (.leaf a) (leaf P side a) := by
  cases a with
  | emit b c =>
    cases side
    · exact ⟨_,.cons (.rule _ ((left_rules P _).mpr ⟨c,b,rfl⟩)) (.refl _)⟩
    · exact ⟨_,.cons (.rule _ ((right_rules P _).mpr (.inl ⟨c,.inr ⟨b,rfl⟩⟩))) (.refl _)⟩
  | test i c =>
    cases i
    · cases side
      · exact ⟨_,.refl _⟩
      · exact ⟨_,.cons (.rule _ ((right_rules P _).mpr (.inl ⟨c,.inl rfl⟩))) (.refl _)⟩
    · exact ⟨_,.refl _⟩
  | _ => exact ⟨_,.refl _⟩

private theorem normalize_join (side : Bool) (l r : Raw C S) :
    ∃ n, Path (Rewrite (rules P side)) n (.fork l r) (join P side l r) := by
  unfold join
  split
  · next s t =>
    exact ⟨_,.cons (.rule _ ((right_rules P _).mpr (.inr ⟨s,t,rfl⟩))) (.refl _)⟩
  · exact ⟨_,.refl _⟩

theorem normalize (side : Bool) (s : Raw C S) :
    ∃ n, Path (Rewrite (rules P side)) n s (normal P side s) := by
  induction s with
  | leaf a => exact normalize_leaf P side a
  | fork l r ih jh =>
    obtain ⟨i,a⟩ := ih
    obtain ⟨j,b⟩ := jh
    obtain ⟨k,c⟩ := normalize_join P side (normal P side l) (normal P side r)
    have h := a.map (fun t => t.fork r) (T := Rewrite (rules P side)) (fun h => .left r h)
    have g := b.map (Data.fork (normal P side l)) (T := Rewrite (rules P side))
      (fun h => .right _ h)
    exact ⟨_,h.trans (g.trans c)⟩

theorem equates_iff : Equates (rules P side) s t ↔ normal P side s = normal P side t := by
  refine ⟨invariant P,fun h => ?_⟩
  obtain ⟨_,l⟩ := normalize P side s
  obtain ⟨_,r⟩ := normalize P side t
  rw [h] at l
  exact .trans (equates P l) (.symm (equates P r))

theorem terminal (side : Bool) (s t : Raw C S) :
    ¬ Rewrite (rules P side) (normal P side s) t := by
  intro h
  obtain ⟨n,g⟩ := normalize P side s
  have e := invariant P (equates P (g.trans (.cons h (.refl _))))
  obtain ⟨k,f⟩ := normalize P side t
  rw [← e] at f
  have := elapsed P f
  have := decrease P h
  omega

/-- Any two reduction paths join at the same irreducible tree. -/
theorem confluent {u : Raw C S} {i j}
    (l : Path (Rewrite (rules P side)) i s t)
    (r : Path (Rewrite (rules P side)) j s u) :
    ∃ a b, Path (Rewrite (rules P side)) a t (normal P side s) ∧
      Path (Rewrite (rules P side)) b u (normal P side s) := by
  obtain ⟨a,h⟩ := normalize P side t
  obtain ⟨b,g⟩ := normalize P side u
  rw [← invariant P (equates P l)] at h
  rw [← invariant P (equates P r)] at g
  exact ⟨a,b,h,g⟩

end JCA.TwoVars.ShortLean
