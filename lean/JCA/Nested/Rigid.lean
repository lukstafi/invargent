import JCA.Nested.Inputs

namespace JCA.Nested
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat} {U : Fin n → Prop}
    {D E : Constraint rank (Fin n)} {δ : Sub rank n}

/-- A variable-variable disagreement can be oriented in either direction. -/
theorem flip {p q u : Pattern rank (Fin n)} {ds : List Nat} {x y : Fin n}
    (w : Walk p q ds x u) (eq : u = hole y) : Walk p q ds y (hole x) := by
  induction w with
  | left x u diff => subst u; exact .right _ _ (Ne.symm diff)
  | right x u diff => subst u; exact .left _ _ (Ne.symm diff)
  | down i _ ih => exact .down i (ih eq)

theorem orient (A : Alphabet rank) (total : Total U [] E)
    {e : Eqn rank (Fin n)} (mem : e ∈ E) (diff : e.lhs ≠ e.rhs) :
    ∃ a : Pivot rank (Fin n), a.InSystem E ∧ ¬ U a.var := by
  obtain ⟨t,_,ok⟩ := total (fun _ => A.base) (by simp [Holds])
  obtain ⟨ds,x,u,w⟩ := Walk.find diff (ok e mem)
  by_cases input : U x
  · have arbitrary (g : Env rank n) : ∃ t, Agree U g t ∧ g x = u.eval t := by
      obtain ⟨t,agree,ok⟩ := total g (by simp [Holds])
      exact ⟨t,agree,(agree x input).trans (w.force (ok e mem))⟩
    cases u with
    | node f args =>
      obtain ⟨v,ne⟩ := A.avoid f
      obtain ⟨_,_,eq⟩ := arbitrary (fun _ => v)
      exact (ne _ eq).elim
    | hole y =>
      refine ⟨⟨ds,y,hole x⟩,⟨e,mem,flip w rfl⟩,?_⟩
      intro uy
      have ne : y ≠ x := by rintro rfl; exact w.different rfl
      let g : Env rank n := fun z =>
        .node (if z = x then A.first else A.second) (fun _ => A.base)
      obtain ⟨t,h,eq⟩ := arbitrary g
      have same := (Tree.node.inj (show g x = g y from eq.trans (h y uy).symm)).1
      exact A.diff (by simpa [ne] using same)
  · exact ⟨⟨ds,x,u⟩,⟨e,mem,w⟩,input⟩

theorem rigid (A : Alphabet rank) (E : Constraint rank (Fin n)) (total : Total U [] E)
    (xs : List (Fin n)) (cover : Covers E xs) :
    ∃ ps, Run E ps ∧ Fixes U (compose ps) ∧ ps.length ≤ xs.length := by
  classical
  by_cases diff : ∃ e ∈ E, e.lhs ≠ e.rhs
  · obtain ⟨e,me,ne⟩ := diff
    obtain ⟨a,mem,output⟩ := orient A total me ne
    obtain ⟨θ,_,sat⟩ := total (fun _ => A.base) (by simp [Holds])
    obtain ⟨ys,lt,next,_⟩ := Pivot.reduces mem cover sat
    have still : Total U [] (E.map (Eqn.map a.bind)) := by
      intro g empty
      obtain ⟨t,eq,h⟩ := total g empty
      exact ⟨t,eq,Pivot.next mem h⟩
    obtain ⟨ps,rest,fix,len⟩ := rigid A _ still ys next
    refine ⟨a :: ps,.step mem rest,?_,by simp only [List.length_cons]; omega⟩
    intro i ui
    have neq : i ≠ a.var := fun eq => output (eq ▸ ui)
    simp only [compose,Pivot.bind,if_neg neq,sub,fix i ui]
  · exact ⟨[],.done (fun e mem => Classical.byContradiction (fun ne => diff ⟨e,mem,ne⟩)),
      fun _ _ => rfl,Nat.zero_le _⟩
termination_by xs.length

theorem output_template (A : Alphabet rank) (pure : InputOnly U D) (sat : ∃ g, Holds D g)
    (total : Total U D E) : ∃ σ, Template U D E σ := by
  obtain ⟨g,active⟩ := sat
  obtain ⟨_,run,_⟩ := guided D active _ (covered D)
  have inside := only_inputs pure run
  have all := total_after run.mgu inside total
  obtain ⟨ps,psRun,fix,_⟩ := rigid A _ all _ (covered _)
  exact ⟨_,lift_template run.mgu inside
    ⟨fix,fun g _ => psRun.unifies.instances g,fun _ _ h => funext (psRun.ground h)⟩⟩

/-- Two unifications suffice. All residual input variables in the second
    are rigid. A successful run never needs to bind one of them. -/
theorem two_runs (A : Alphabet rank) (pure : InputOnly U D) :
    ((∃ g, Holds D g) ∧ Total U D E) ↔
      ∃ ps qs, Run D ps ∧ Run (E.map (Eqn.map (compose ps))) qs ∧
        Fixes U (compose qs) := by
  constructor
  · rintro ⟨⟨_,sat⟩,total⟩
    obtain ⟨ps,run,_⟩ := guided D sat _ (covered D)
    have all := total_after run.mgu (only_inputs pure run) total
    obtain ⟨qs,rest,fix,_⟩ := rigid A _ all _ (covered _)
    exact ⟨_,_,run,rest,fix⟩
  · rintro ⟨ps,qs,run,rest,fix⟩
    have temp := lift_template run.mgu (only_inputs pure run)
      (σ := compose qs) (E := E) ⟨fix,fun g _ => rest.unifies.instances g,
        fun _ _ h => funext (rest.ground h)⟩
    exact ⟨⟨_,run.unifies.instances fun _ => A.base⟩,
      fun g sat => ⟨_,fix.agree g,temp.solves g sat⟩⟩

end JCA.Nested
