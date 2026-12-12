import JCA.Maximal.Uniform

namespace JCA.Maximal.Relax
open Pattern

variable {S I X Y : Type} {rank : S → Nat} {n : Nat}
  {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)}

/-- Prefix validity and consistency pass to a larger answer. Relevance
    passes to a smaller one. Thus every intermediate pattern succeeds. -/
theorem between (A : Alphabet rank) {R T : Public rank n} {P : Tuple rank n X}
    (lo : Admissible U D C R) (hi : Admissible U D C T)
    (larger : Above (inst P) R) (smaller : Above T (inst P)) :
    Admissible U D C (inst P) := by
  obtain ⟨⟨_,E,rfl,valid⟩,active⟩ := lo
  obtain ⟨play,legal,win⟩ := valid (fun _ => A.base)
  have wins : Wins U P := ⟨play,legal,fun x => larger _ ⟨_,win x⟩⟩
  refine (admissible_iff A _).mpr ⟨(presentation_criterion U P A).2.mp wins,?_⟩
  intro i
  obtain ⟨g,h,d⟩ := (active i).1
  exact ⟨⟨g,larger g h,d⟩,fun t h => (hi.2 i).2 t (smaller t h)⟩

def plug (t : Pattern rank Y) : Option Y → Pattern rank Y
  | none => t
  | some y => hole y

def relax [DecidableEq X] (σ : X → Pattern rank Y) (x y : X) : Pattern rank (Option Y) :=
  if y = x then hole none else (σ y).sub (fun z => hole (some z))

theorem undo [DecidableEq X] (σ : X → Pattern rank Y) (x : X) (p : Pattern rank X) :
    (p.sub (relax σ x)).sub (plug (σ x)) = p.sub σ := by
  rw [sub_sub]
  apply congr_sub
  intro y _
  unfold relax
  split
  · rename_i h; subst y; rfl
  · rw [sub_sub]; exact sub_id _

/-- If relaxing x fails to enlarge the projection, the image of x had
    to be a bare parameter not shared with any other visible image. -/
theorem private_image [DecidableEq X] (A : Alphabet rank) (P : Tuple rank n X)
    (σ : X → Pattern rank Y) {x i} (hx : occurs x (P i))
    (back : Above (inst fun j => (P j).sub σ) (inst fun j => (P j).sub (relax σ x))) :
    (∃ y, σ x = hole y) ∧ ∀ z j, occurs z (P j) → σ z = σ x → z = x := by
  obtain ⟨τ,e⟩ := (match_iff A ..).mp back
  have eq (j) (w) (h : occurs w (P j)) : (σ w).sub τ = relax σ x w := by
    have step := e j
    rw [sub_sub] at step
    exact Uniform.fixed step h
  have hit := eq i x hx
  rw [relax,if_pos rfl] at hit
  cases key : σ x with
  | node => rw [key] at hit; contradiction
  | hole y =>
    refine ⟨⟨y,rfl⟩,?_⟩
    intro z j hz same
    by_cases test : z = x
    · exact test
    have other := eq j z hz
    rw [relax,if_neg test,same] at other
    rw [key] at hit
    exact (Option.noConfusion (hole.inj (hit.symm.trans other)))

/-- One step abstracts a nonempty selection of occurrences of a single
    subtree, reusing one fresh parameter for the whole selection. When
    the subtree is a parameter this splits a class of equal leaves. -/
theorem step (A : Alphabet rank) (P : Tuple rank n X) (Q : Tuple rank n Y)
    (up : Above (inst P) (inst Q)) (strict : ¬ Above (inst Q) (inst P)) :
    ∃ (R : Tuple rank n (Option Y)) (t : Pattern rank Y),
      (∀ i, (R i).sub (plug t) = Q i) ∧ Above (inst P) (inst R) ∧ ¬ Above (inst Q) (inst R) := by
  classical
  obtain ⟨σ,h⟩ := (match_iff A ..).mp up
  have exists_cut : ∃ x i, occurs x (P i) ∧
      ¬ Above (inst Q) (inst fun j => (P j).sub (relax σ x)) := by
    apply Classical.byContradiction
    intro no
    have back (x i) (o : occurs x (P i)) :
        Above (inst fun j => (P j).sub σ) (inst fun j => (P j).sub (relax σ x)) := by
      rw [funext h]
      exact Classical.byContradiction (fun bad => no ⟨x,i,o,bad⟩)
    let rep := fun y => ∃ x, (∃ i, occurs x (P i)) ∧ σ x = hole y
    let τ := fun y => if e : rep y then hole e.choose else lift A.base
    apply strict
    refine (match_iff A ..).mpr ⟨τ,?_⟩
    intro i
    rw [← h,sub_sub]
    refine (congr_sub _ ?_).trans (sub_id _)
    intro x o
    obtain ⟨⟨y,e⟩,unique⟩ := private_image A P σ o (back x i o)
    have here : rep y := ⟨x,⟨i,o⟩,e⟩
    obtain ⟨j,occ⟩ := here.choose_spec.1
    rw [e,sub,show τ y = hole here.choose from dif_pos here,
      unique _ _ occ (here.choose_spec.2.trans e.symm)]
  obtain ⟨x,_,_,ne⟩ := exists_cut
  exact ⟨_,σ x,fun j => (undo σ x _).trans (h j),
    (match_iff A ..).mpr ⟨relax σ x,fun _ => rfl⟩,ne⟩

end JCA.Maximal.Relax
