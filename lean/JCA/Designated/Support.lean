import JCA.Designated.Core

namespace JCA.Designated
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat} {η : Inputs rank n}
  {p : Term rank n} {x : Fin n} {mark : Tree rank → Prop}

/-- Reuse a unification path to select a particular leaf. The auxiliary
    right side spells out the joint ground value. -/
theorem support_walk (η : Inputs rank n) (occ : occurs x p) :
    ∃ ds, Walk p (lift (p.eval η)) ds x (lift (η x)) := by
  induction p with
  | hole y =>
    cases (show x = y from occ)
    exact ⟨_,.left _ _ (fun eq => no_lift _ x (eq ▸ (show occurs x (hole x : Term rank n) from rfl)))⟩
  | node g args ih =>
    obtain ⟨i,h⟩ := occ
    obtain ⟨ds,w⟩ := ih i h
    exact ⟨_,Walk.down (ys := fun i => lift ((args i).eval η)) i w⟩

/-- If projection lost the requested occurrence, two assignments differing
    only there would still agree on the compressed equation. Path replay
    would then force the two distinct values to coincide. -/
theorem support_force (A : Alphabet rank) (P : Plan η)
    (path : Linked η P.choices x (lift (η x)) p (lift (p.eval η))) :
    occurs x (P.project p) := by
  obtain ⟨a,b,ne⟩ := Maximal.different A
  apply Classical.byContradiction
  intro no
  have forced (v : Tree rank) : v = (P.project (lift (η x))).eval P.witness := by
    let t := fun i => if i = x then v else P.witness i
    have fixed (q : Term rank n) (absent : ¬ occurs x (P.project q)) :
        (P.project q).eval t = (P.project q).eval P.witness :=
      congr_eval _ fun j o => if_neg (fun e : j = x => absent (e ▸ o))
    have ground (y : Tree rank) : ¬ occurs x (P.project (lift y)) :=
      fun o => no_lift _ _ (P.scope _ _ o)
    have eq : (P.project p).eval t = (P.project (lift (p.eval η))).eval t := by
      rw [fixed p no,fixed _ (ground _),P.witness_eval p,P.witness_eval (lift _),eval_lift]
    have h := P.force t path eq
    rw [fixed _ (ground _)] at h
    exact (show t x = v from if_pos rfl).symm.trans h
  exact ne ((forced a).trans (forced b).symm)

theorem support_request (A : Alphabet rank) (occ : occurs x p)
    (root : mark (p.eval η)) (leaf : mark (η x)) :
    ∃ r : Request mark, ∀ P : Plan η, Keeps P.choices r.get → occurs x (P.project p) := by
  obtain ⟨_,w⟩ := support_walk η occ
  obtain ⟨r,h⟩ := request w (eval_lift _ _).symm root leaf
  exact ⟨r,fun P keep => support_force A P (h _ keep)⟩

/-- One path per (term,name) pair suffices. The number of syntactic
    occurrences of a name may be unbounded. -/
theorem support_requests (A : Alphabet rank) (ts : List (Term rank n × Fin n))
    (roots : ∀ t ∈ ts, mark (t.1.eval η)) (leaves : ∀ i, mark (η i)) :
    ∃ r : Choices rank, Correct mark r ∧ (∀ v, (r v).length ≤ ts.length) ∧
      ∀ P : Plan η, Keeps P.choices r → ∀ t ∈ ts, occurs t.2 t.1 → occurs t.2 (P.project t.1) := by
  induction ts with
  | nil =>
    exact ⟨_,(Request.empty mark).correct,fun _ => Nat.le_refl _,
      fun _ _ _ m => by cases m⟩
  | cons t ts ih =>
    obtain ⟨r,c,b,h⟩ := ih (fun u m => roots u (.tail _ m))
    by_cases occ : occurs t.2 t.1
    · obtain ⟨s,path⟩ := support_request A occ (roots t (.head _)) (leaves _)
      refine ⟨fun v => s.get v ++ r v,?_,?_,?_⟩
      · intro v ds m
        exact (List.mem_append.mp m).elim (s.correct _ _) (c _ _)
      · intro v
        have := b v
        have := s.one v
        simp only [List.length_append,List.length_cons]
        omega
      · intro P keep u m
        rcases List.mem_cons.mp m with rfl | mem
        · exact fun _ => path P (fun v ds m => keep v ds (List.mem_append_left _ m))
        · exact h P (fun v ds m => keep v ds (List.mem_append_right _ m)) u mem
    · refine ⟨r,c,fun v => Nat.le_succ_of_le (b v),?_⟩
      intro P keep u m o
      rcases List.mem_cons.mp m with rfl | mem
      · exact (occ o).elim
      · exact h P keep u mem o

end JCA.Designated
