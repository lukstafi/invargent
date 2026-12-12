import JCA.Maximal.Independent

namespace JCA.Maximal.Example.Ladder
open Pattern
variable {H : Type} {σ : H → Term Name} {x t y z : Term H} {m : Nat}

/-- If matching erased a fork or separated its repeated parameter,
    the x coordinate admits a fork with different children. -/
theorem x_cases (hx : x.sub σ = X m) :
    (∀ θ, ∃ ρ, x.eval θ = (X m).eval ρ) ∨
    (∃ θ, x.eval θ = pad m (f b a)) := by
  classical
  induction m generalizing x with
  | zero =>
    rw [X] at hx
    rcases sub_pair_inv hx with ⟨_,rfl,_⟩ | ⟨_,_,rfl,hu,hv⟩
    · exact .inr ⟨fun _ => f b a,rfl⟩
    obtain ⟨u,rfl,_⟩ := sub_hole_inv hu
    obtain ⟨v,rfl,_⟩ := sub_hole_inv hv
    by_cases eq : v = u
    · subst v
      left
      exact fun θ => ⟨fun _ => θ u,by rw [X,eval_pair,eval_pair]; rfl⟩
    · right
      refine ⟨update (fun _ => a) u b,?_⟩
      rw [eval_pair,eval,eval,update_self,update_other _ _ eq]; rfl
  | succ m ih =>
    rw [X] at hx
    rcases sub_pair_inv hx with ⟨_,rfl,_⟩ | ⟨_,v,rfl,hu,hv⟩
    · exact .inr ⟨fun _ => pad (m+1) (f b a),rfl⟩
    obtain ⟨u,rfl,hU⟩ := sub_hole_inv hu
    rcases ih hv with good | ⟨θ,bad⟩
    · left
      intro θ
      obtain ⟨ρ,eq⟩ := good θ
      refine ⟨update ρ (.left m) (θ u),?_⟩
      rw [X,eval_pair,eval_pair,eval,eval,update_self,eval_update _ _ (freshX m),eq]
    · right
      refine ⟨update θ u a,?_⟩
      rw [eval_pair,eval,update_self,eval_update _ _ (fresh_of_sub hU hv (freshX m)),bad]
      rfl

/-- The upper ends of the two links are y's first child and z. The
    lower ends are the two leaves of T's fork. A cut in the chain
    above the fork, or either broken link, lets the fork take equal
    children while the upper ends differ. -/
theorem t_cases {p s : H} (hp : σ p = hole .p) (hs : σ s = hole .s) (ht : t.sub σ = T m) :
    (∀ θ, ∃ ρ, t.eval θ = (T m).eval ρ ∧ ρ .p = θ p ∧ ρ .s = θ s) ∨
    (∃ d θ, θ p = a ∧ θ s = b ∧ t.eval θ = pad m (f d d)) := by
  classical
  have ps : p ≠ s := by rintro rfl; rw [hp] at hs; cases hs
  have cut (k : Nat) {u : H} (hu : σ u = T k) :
      ∃ d θ, θ p = a ∧ θ s = b ∧ (hole u : Term H).eval θ = pad k (f d d) := by
    have pu : p ≠ u := by rintro rfl; rw [hp] at hu; cases k <;> contradiction
    have su : s ≠ u := by rintro rfl; rw [hs] at hu; cases k <;> contradiction
    refine ⟨a,update (update (fun _ => a) s b) u (pad k (f a a)),?_⟩
    rw [eval,update_other _ _ pu,update_other _ _ su,update_self,update_self,update_other _ _ ps]
    exact ⟨rfl,rfl,rfl⟩
  induction m generalizing t with
  | zero =>
    rw [T] at ht
    rcases sub_pair_inv ht with ⟨_,rfl,h⟩ | ⟨_,_,rfl,hu,hv⟩
    · exact .inr (cut 0 h)
    obtain ⟨u,rfl,hU⟩ := sub_hole_inv hu
    obtain ⟨v,rfl,hV⟩ := sub_hole_inv hv
    by_cases us : u = s
    · subst u
      by_cases vp : v = p
      · subst v
        left
        intro θ
        refine ⟨update (fun _ => θ p) .s (θ s),?_⟩
        simp [T,eval,update]
      · right
        refine ⟨b,update (fun _ => b) p a,?_⟩
        simp [eval,update,Ne.symm ps,vp,pad]
    · right
      have vs : v ≠ s := by rintro rfl; rw [hs] at hV; cases hV
      refine ⟨a,update (fun _ => a) s b,?_⟩
      simp [eval,update,ps,us,vs,pad]
  | succ m ih =>
    rw [T] at ht
    rcases sub_pair_inv ht with ⟨_,rfl,h⟩ | ⟨_,v,rfl,hu,hv⟩
    · exact .inr (cut (m+1) h)
    obtain ⟨u,rfl,hU⟩ := sub_hole_inv hu
    rcases ih hv with good | ⟨d,θ,e₁,e₂,bad⟩
    · left
      intro θ
      obtain ⟨ρ,eq,hp',hs'⟩ := good θ
      refine ⟨update ρ (.right m) (θ u),?_,hp',hs'⟩
      rw [T,eval_pair,eval_pair,eval,eval,update_self,eval_update _ _ (freshT m),eq]
    · right
      have pu : p ≠ u := by rintro rfl; rw [hp] at hU; cases hU
      have su : s ≠ u := by rintro rfl; rw [hs] at hU; cases hU
      refine ⟨d,update θ u a,?_,?_,?_⟩
      · rw [update_other _ _ pu,e₁]
      · rw [update_other _ _ su,e₂]
      · rw [eval_pair,eval,update_self,eval_update _ _ (fresh_of_sub hU hv (freshT m)),bad]
        rfl

theorem yz_cases (hy : y.sub σ = Y m) (hz : z.sub σ = Z) :
    (∀ θ, ∃ ρ, y.eval θ = (Y m).eval ρ ∧ z.eval θ = Z.eval ρ) ∨
    (∃ d θ, y.eval θ = f a (pad m (f d d)) ∧ z.eval θ = b) := by
  classical
  obtain ⟨s,rfl,hs⟩ := sub_hole_inv hz
  rcases sub_pair_inv hy with ⟨u,rfl,hu⟩ | ⟨_,_,rfl,hp,ht⟩
  · right
    have su : s ≠ u := by rintro rfl; rw [hs] at hu; contradiction
    refine ⟨a,update (fun _ => b) u (f a (pad m (f a a))),update_self ..,?_⟩
    exact update_other _ _ su
  obtain ⟨p,rfl,hP⟩ := sub_hole_inv hp
  rcases t_cases hP hs ht with good | ⟨d,θ,e₁,e₂,bad⟩
  · left
    intro θ
    obtain ⟨ρ,eq,hp',hs'⟩ := good θ
    refine ⟨ρ,?_,hs'.symm⟩
    rw [Y,eval_pair,eval_pair,eval,eval,hp',eq]
  · right
    exact ⟨d,θ,by rw [eval_pair,eval,e₁,bad],e₂⟩

end JCA.Maximal.Example.Ladder
