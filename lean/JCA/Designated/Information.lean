import JCA.Maximal.Check

namespace JCA.Designated
open Pattern

variable {S X : Type} {rank : S → Nat}

/-- A source copies the supplied value. At every other coordinate the
    allowed sources determine the move. -/
structure Information (X : Type) where
  source : X → Prop
  sees : X → X → Prop

namespace Information

variable (I : Information X)

def Legal (play : (X → Tree rank) → X → Tree rank) :=
  (∀ x, I.source x → ∀ t, play t x = t x) ∧
  ∀ x, ¬ I.source x → ∀ t u, (∀ y, I.source y → I.sees x y → t y = u y) → play t x = play u x

def Wins (E : Constraint rank X) :=
  ∃ play, I.Legal play ∧ ∀ t, Holds E (play t)

def Strategy (G : X → Pattern rank X) :=
  (∀ x, I.source x → G x = hole x) ∧
  ∀ x, ¬ I.source x → ∀ y, occurs y (G x) → I.source y ∧ I.sees x y

/-- After unification, each independently chosen input must be a bare
    residual. No other input shares it. Every coordinate in which this
    residual occurs must be allowed to read that input. -/
def Scope (P : X → Pattern rank X) :=
  ∀ i, I.source i → ∃ p, P i = hole p ∧
    (∀ j, I.source j → P j = hole p → i = j) ∧
    ∀ x, ¬ I.source x → occurs p (P x) → I.sees x i

variable {I} {P G : X → Pattern rank X} {E : Constraint rank X}

theorem realize (scope : I.Strategy G) (wins : Unifies E G) : I.Wins E := by
  refine ⟨fun t x => (G x).eval t,⟨?_,?_⟩,wins.instances⟩
  · intro x source t
    simp only [scope.1 x source,eval]
  · intro x computed t u same
    exact congr_eval _ fun y occ =>
      same y (scope.2 x computed y occ).1 (scope.2 x computed y occ).2

theorem necessary (A : Alphabet rank) (mgu : MGU E P) (ok : I.Wins E) : I.Scope P := by
  classical
  obtain ⟨play,legal,win⟩ := ok
  obtain ⟨a,b,ne⟩ := Maximal.different A
  intro i hi
  have fixed (t) (x) : (P x).eval (play t) = play t x := congrFun (mgu.ground (win t)) x
  cases e : P i with
  | node g =>
    obtain ⟨v,no⟩ := A.avoid g
    have h := fixed (fun _ => v) i
    rw [e,legal.1 i hi] at h
    exact (no _ h.symm).elim
  | hole p =>
    let t := fun x => if x = i then a else b
    have atI (u) : play u p = u i := by
      have eq := fixed u i
      rw [e,eval,legal.1 i hi] at eq
      exact eq
    refine ⟨p,rfl,?_,?_⟩
    · intro j hj eq
      by_cases same : i = j
      · exact same
      have h := fixed t j
      rw [eq,eval,atI,legal.1 j hj] at h
      exact (ne (by simpa [t,Ne.symm same] using h)).elim
    · intro x hx occ
      apply Classical.byContradiction
      intro no
      have eq : play t x = play (fun _ => b) x := by
        apply legal.2 x hx
        intro j _ seen
        exact if_neg (fun e : j = i => no (e ▸ seen))
      have same := recover occ ((fixed t x).trans (eq.trans (fixed (fun _ => b) x).symm))
      rw [atI,atI] at same
      exact ne (by simpa [t] using same)

theorem term_of_scope (a : Tree rank) (mgu : MGU E P) (ok : I.Scope P) :
    ∃ G, I.Strategy G ∧ Unifies E G := by
  classical
  let named := fun p => ∃ i, I.source i ∧ P i = hole p
  let σ := fun p => if h : named p then hole h.choose else lift a
  refine ⟨fun x => (P x).sub σ,⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨p,e,unique,_⟩ := ok i hi
    have h : named p := ⟨i,hi,e⟩
    simp only [e,sub,σ,dif_pos h]
    exact congrArg hole (unique _ h.choose_spec.1 h.choose_spec.2).symm
  · intro x hx y occ
    obtain ⟨p,o,h⟩ := (occurs_sub ..).mp occ
    unfold σ at h
    split at h
    · rename_i namedP
      cases (show y = namedP.choose from h)
      obtain ⟨hi,e⟩ := namedP.choose_spec
      obtain ⟨q,e',_,allowed⟩ := ok _ hi
      cases hole.inj (e.symm.trans e')
      exact ⟨hi,allowed x hx o⟩
    · exact (no_lift _ _ h).elim
  · intro e m
    rw [← sub_sub,← sub_sub,mgu.unifies e m]

theorem generic (A : Alphabet rank) :
    I.Wins E ↔ ∃ G, I.Strategy G ∧ Unifies E G := by
  constructor
  · intro h
    obtain ⟨g,l,win⟩ := h
    obtain ⟨_,mgu⟩ := mgu_of_holds (win (fun _ => A.base))
    exact term_of_scope A.base mgu (necessary A mgu ⟨g,l,win⟩)
  · exact fun ⟨_,s,w⟩ => realize s w

theorem criterion (A : Alphabet rank) (mgu : MGU E P) : I.Wins E ↔ I.Scope P :=
  ⟨necessary A mgu,fun h => (generic A).mpr (term_of_scope A.base mgu h)⟩

end Information
end JCA.Designated
