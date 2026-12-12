import JCA.Designated.Rewrite

namespace JCA.Designated
open Pattern

variable {S B : Type} {rank : S → Nat} {n : Nat}
    (β : B → Tree rank) (E : Matrix rank n B)

def freeze : Var n B → Pattern rank (Var n Empty)
  | .inl i => hole (.inl i)
  | .inr x => lift (β x)

def ground := E.map (Eqn.map (freeze β))

theorem freeze_occ (p : Pattern rank (Var n B)) (i) :
    occurs (.inl i) (p.sub (freeze β)) ↔ occurs (.inl i) p := by
  rw [occurs_sub]
  constructor
  · rintro ⟨j|x,h,e⟩
    · cases Sum.inl.inj e
      exact h
    · exact (no_lift _ _ e).elim
  · exact fun h => ⟨_,h,rfl⟩

theorem freeze_eval (p : Pattern rank (Var n B)) (g : Fin n → Tree rank) (b) :
    (p.sub (freeze β)).eval (Sum.elim g b) = p.eval (Sum.elim g β) := by
  rw [eval_sub]
  apply congr_eval
  rintro (i|x) _
  · rfl
  · simp [freeze]

theorem ground_holds (g : Fin n → Tree rank) (b) :
    Holds (ground β E) (Sum.elim g b) ↔ Holds E (Sum.elim g β) := by
  simp only [ground,Holds,List.forall_mem_map,Eqn.map,freeze_eval]

variable {U T K : Mask n} {order : Comparison n} {mode : Rule}

theorem grounding : Rewrite U E (Eqn.map (freeze β)) := by
  constructor
  · intro e _ i eq
    rw [Eqn.map,eq]; rfl
  · exact fun e _ i => (freeze_occ β _ i).mp
  · intro e _ i
    simp only [uses_iff,Eqn.map,freeze_occ]
  · intro e _ ok b
    obtain ⟨play,l,win⟩ := ok β
    exact ⟨play,l,fun t => (ground_holds β [e] _ _).mpr (win t)⟩

variable [DecidablePred T] {pub : Comparison n} {priv : Mask n}

theorem ground_leading (ok : Leading U T (reads pub priv) E) :
    Leading U T (reads pub priv) (ground β E) := by
  obtain ⟨w,p,v⟩ := ok
  let w' := fun i => (w i).sub (freeze β)
  refine ⟨w',?_,?_⟩
  · rintro i hi (j|x) occ
    · exact p i hi _ ((freeze_occ β _ _).mp occ)
    · cases x
  · intro b
    obtain ⟨play,l,win⟩ := v β
    refine ⟨play,l,?_⟩
    intro t
    have eq := (valid_holds T E w _).mp (win t)
    rw [valid_holds,ground,holds_map]
    have same :
        (fun x => (freeze β x).eval
          (fun y => (replace T w' y).eval (Sum.elim (play t) b))) =
        (fun x => (replace T w x).eval (Sum.elim (play t) β)) := by
      funext x
      cases x with
      | inr x => simp [freeze,replace,eval]
      | inl i =>
        simp only [freeze,eval,replace]
        split
        · exact freeze_eval β _ _ _
        · rfl
    rw [same]
    exact eq

variable {D C : Constraint rank (Fin n)}

theorem ground_answer
    (ok : LeadAnswer U K order T mode (fun _ : Unit => D) (fun _ => C) (reads pub priv) E)
    (heads : mode ≠ .weak → PublicHeads E)
    (active : ∃ g, Holds E (Sum.elim g β) ∧ Holds D g) :
    LeadAnswer U K order T mode (fun _ : Unit => D) (fun _ => C) (reads pub priv) (ground β E) := by
  obtain ⟨g,h,d⟩ := active
  refine ⟨(grounding β E).escape heads ok.1,ground_leading β E ok.2.1,fun _ =>
    ⟨⟨g,⟨Empty.elim,(ground_holds β E _ _).mpr h⟩,d⟩,?_⟩⟩
  rintro t ⟨b,holds⟩
  exact (ok.2.2 ()).2 _ ⟨β,(ground_holds β E _ b).mp holds⟩

/-- Round 31. Choose private values at a single ordinary active point.
    This works for arbitrary witness permissions, even when the private
    inputs themselves are forbidden. -/
theorem no_private :
    HasLead U K order T mode (fun _ : Unit => D) (fun _ => C) pub priv ↔
    ∃ F : Matrix rank n Empty,
      LeadAnswer U K order T mode (fun _ : Unit => D) (fun _ => C) (reads pub priv) F := by
  constructor
  · rintro ⟨X,F,esc,v,rows⟩
    obtain ⟨g,⟨b,sat⟩,d⟩ := (rows ()).1
    by_cases weak : mode = .weak
    · exact ⟨_,ground_answer b F ⟨esc,v,rows⟩ (fun h => (h weak).elim) ⟨g,sat,d⟩⟩
    have solved : Solved F := by
      cases mode with
      | weak => exact (weak rfl).elim
      | strong => exact esc.1
      | both => exact esc.2.1
    have sub : (F.filter publicHead).Sublist F := List.filter_sublist
    have heads : PublicHeads (F.filter publicHead) :=
      fun e m => (publicHead_iff _).mp (List.mem_filter.mp m).2
    exact ⟨_,ground_answer b _ ⟨escape_sublist sub esc,leading_sublist sub v,
      by rwa [delete_private solved]⟩ (fun _ => heads) ⟨g,fun e m => sat e (sub.subset m),d⟩⟩
  · exact fun ⟨F,h⟩ => ⟨Empty,F,h⟩

end JCA.Designated
