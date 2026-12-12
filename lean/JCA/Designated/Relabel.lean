import JCA.Designated.Ground

namespace JCA.Designated.Seed
open Pattern

variable {S X B : Type} {rank : S → Nat} {n : Nat}
    (a : Tree rank) (f : B → Option X)

/-- Rename the private coordinates that label public holes. Freeze the
    rest. The map need not be injective for preservation of validity. -/
def change : Var n B → Pattern rank (Var n X)
  | .inl i => hole (.inl i)
  | .inr b => match f b with
    | some x => hole (.inr x)
    | none => lift a

def pull (β : X → Tree rank) (b : B) := ((f b).map β).getD a

def relabel (E : Matrix rank n B) := E.map (Eqn.map (change a f))

theorem change_occ (p : Pattern rank (Var n B)) (i) :
    occurs (.inl i) (p.sub (change a f)) ↔ occurs (.inl i) p := by
  rw [occurs_sub]
  constructor
  · rintro ⟨j|x,h,e⟩
    · cases Sum.inl.inj e
      exact h
    · rw [change] at e
      split at e
      · cases e
      · exact (no_lift _ _ e).elim
  · exact fun h => ⟨_,h,rfl⟩

theorem change_eval (g : Fin n → Tree rank) (β : X → Tree rank) :
    (fun i => (change a f i).eval (Sum.elim g β)) = Sum.elim g (pull a f β) := by
  funext x
  cases x with
  | inl => rfl
  | inr b => cases e : f b <;> simp [change,pull,e,eval]

theorem relabel_iff (E : Matrix rank n B) (g : Fin n → Tree rank) (β : X → Tree rank) :
    Holds (relabel a f E) (Sum.elim g β) ↔ Holds E (Sum.elim g (pull a f β)) := by
  rw [relabel,holds_map,change_eval]

variable {U K T : Mask n} {order : Comparison n} {mode : Rule}
    {E : Matrix rank n B}

theorem rewrite : Rewrite U E (Eqn.map (change a f)) := by
  constructor
  · intro e _ i eq
    rw [Eqn.map,eq]; rfl
  · exact fun e _ i => (change_occ a f _ i).mp
  · intro e _ i
    simp only [uses_iff,Eqn.map,change_occ]
  · intro e _ ok b
    obtain ⟨play,l,win⟩ := ok (pull a f b)
    exact ⟨play,l,fun t => (relabel_iff a f [e] _ _).mpr (win t)⟩

variable [DecidablePred T] {pub : Comparison n} {priv : Mask n}

theorem leading_relabel (ok : Leading U T (reads pub priv) E) :
    Leading U T (reads pub priv) (relabel a f E) := by
  obtain ⟨w,p,v⟩ := ok
  let w' := fun i => (w i).sub (change a f)
  refine ⟨w',?_,?_⟩
  · rintro i hi (j|x) occ
    · exact p i hi _ ((change_occ a f _ _).mp occ)
    · obtain ⟨j|b,h,k⟩ := (occurs_sub ..).mp occ
      · cases k
      · exact p i hi _ h
  · intro β
    obtain ⟨play,l,win⟩ := v (pull a f β)
    refine ⟨play,l,?_⟩
    intro t
    rw [valid_holds,relabel,holds_map]
    have same :
        (fun x => (change a f x).eval
          (fun y => (replace T w' y).eval (Sum.elim (play t) β))) =
        (fun x => (replace T w x).eval (Sum.elim (play t) (pull a f β))) := by
      funext x
      cases x with
      | inr b => cases e : f b <;> simp [change,pull,replace,e,eval]
      | inl i =>
        simp only [change,eval,replace]
        split
        · rw [show w' i = _ from rfl,eval_sub,change_eval]
        · rfl
    rw [same]
    exact (valid_holds ..).mp (win t)

end JCA.Designated.Seed
