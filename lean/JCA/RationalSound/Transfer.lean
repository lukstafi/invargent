import JCA.RationalSound.Map

namespace JCA.Rational.Sound

variable {S T X Y : Type} {r : S → Nat} {rank : T → Nat}
    (emb : S → T) (same : ∀ f, rank (emb f) = r f)

theorem force {p q u : Pattern r X} {ds : List Nat} {x : X} (w : Walk p q ds x u)
    (v : X → Tree rank) (agree : eval v (term emb same p) = eval v (term emb same q)) :
    v x = eval v (term emb same u) := by
  induction w with
  | left => exact agree
  | right => exact agree.symm
  | @down g xs ys i _ _ _ _ ih =>
    apply ih
    rw [term,term,eval,eval] at agree
    have eq := congrFun (eq_of_heq (Tree.node.inj agree).2) (Fin.cast (same g).symm i)
    exact eq

theorem preserves {D : Constraint r X} {a : Pivot r X} (hit : a.InSystem D)
    (v : X → Tree rank) (pre : Holds (map emb same D) v) :
    (fun x => eval v (term emb same (a.bind x))) = v := by
  obtain ⟨e,m,w⟩ := hit
  funext x
  unfold Pivot.bind
  split
  · rename_i h
    subst x
    exact (force emb same w v ((map_iff emb same D v).mp pre e m)).symm
  · rfl

theorem factor {D : Constraint r X} {ps} (run : Run D ps)
    (v : X → Tree rank) (pre : Holds (map emb same D) v) :
    (fun x => eval v (term emb same (compose ps x))) = v := by
  induction run with
  | done => rfl
  | @step D a ps hit _ ih =>
    have eq := preserves emb same hit v pre
    have next : Holds (map emb same (D.map (Eqn.map a.bind))) v := by
      rw [map_sub,holds_map,eq]
      exact pre
    funext x
    rw [compose,eval_term_sub,ih next]
    exact congrFun eq x

/-- A finite activation guarantees a successful occurs-checked run.
    Every rational solution still obeys each binding along that run. -/
theorem transfer (A : JCA.Alphabet r) (emb : S → T) (same : ∀ f, rank (emb f) = r f)
    (D C : Constraint r X) (sat : ∃ θ, JCA.Holds D θ)
    (entails : ∀ θ, JCA.Holds D θ → JCA.Holds C θ)
    (v : X → Tree rank) (pre : Holds (map emb same D) v) : Holds (map emb same C) v := by
  obtain ⟨θ,h⟩ := sat
  obtain ⟨ps,run,_⟩ := guided D h _ (covered D)
  apply (map_iff emb same C v).mpr
  intro e m
  have id := (run.mgu.entails A).mp entails e m
  have eq := congrArg (fun p => eval v (term emb same p)) id
  simpa only [eval_term_sub,factor emb same run v pre] using eq

end JCA.Rational.Sound
