import JCA.Designated.Ground
import JCA.Designated.Closed

namespace JCA.Designated
open Pattern

abbrev System {S : Type} (rank : S → Nat) (n : Nat) := Constraint rank (Fin n)

variable {S : Type} {rank : S → Nat} {n : Nat}
    (U T : Mask n) (pub : Comparison n) (priv : Mask n)

def embedTerm (t : Pattern rank (Fin n)) :=
  t.sub (fun i => hole (.inl i : Var n Empty))

def embedEq := Eqn.map (rank := rank) (fun i => hole (.inl i : Var n Empty))

def embed (E : System rank n) : Matrix rank n Empty := E.map embedEq

def unwrap : Var n Empty → Fin n := Sum.elim id Empty.elim

def strip (F : Matrix rank n Empty) : System rank n :=
  F.map (Eqn.map fun x => hole (unwrap x))

@[simp] theorem embed_strip (F : Matrix rank n Empty) : embed (strip F) = F := by
  have eq : (fun x : Var n Empty => embedTerm (rank := rank) (hole (unwrap x))) = hole := by
    funext x
    cases x with
    | inl => rfl
    | inr x => cases x
  have same (p : Pattern rank (Var n Empty)) :
      embedTerm (p.sub fun x => hole (unwrap x)) = p := by
    rw [embedTerm,sub_sub,show (fun x : Var n Empty =>
      (hole (unwrap x)).sub (fun i => hole (.inl i : Var n Empty))) =
        (hole : Var n Empty → Pattern rank (Var n Empty)) from eq,sub_id]
  simp only [embed,strip,List.map_map]
  have h : (embedEq ∘ Eqn.map (fun x : Var n Empty => hole (unwrap x))) =
      (id : Eqn rank (Var n Empty) → _) := by
    funext e
    change Eqn.mk (embedTerm _) (embedTerm _) = e
    simp only [Eqn.map,same]
  rw [h,List.map_id]

theorem embed_holds (E : System rank n) (g : Fin n → Tree rank) (b) :
    Holds (embed E) (Sum.elim g b) ↔ Holds E g := holds_map ..

@[simp] theorem embed_projects (E : System rank n) : projects (embed E) = Holds E := by
  funext g
  apply propext
  exact ⟨fun ⟨b,h⟩ => (embed_holds E g b).mp h,
    fun h => ⟨Empty.elim,(embed_holds E g _).mpr h⟩⟩

@[simp] theorem embed_occ (p : Pattern rank (Fin n)) (i) :
    occurs (.inl i) (embedTerm p) ↔ occurs i p := by
  rw [embedTerm,occurs_sub]
  constructor
  · rintro ⟨j,h,e⟩
    cases Sum.inl.inj e
    exact h
  · exact fun h => ⟨_,h,rfl⟩

def originalGame : Information (Fin n) where
  source := U
  sees i j := j < i

theorem original_iff (E : System rank n) :
    Valid U (embed E) ↔ (originalGame U).Wins E := by
  constructor
  · intro ok
    obtain ⟨p,legal,win⟩ := ok Empty.elim
    exact ⟨p,⟨fun i hi t => legal.1 t i hi,fun i hi t u => legal.2 t u i hi⟩,
      fun t => (embed_holds _ _ _).mp (win t)⟩
  · rintro ⟨p,legal,win⟩ b
    exact ⟨p,⟨fun t i hi => legal.1 i hi t,fun t u i hi => legal.2 i hi t u⟩,
      fun t => (embed_holds _ _ _).mpr (win t)⟩

def PublicClosed :=
  ∀ i, T i → ∀ e, ¬ U e → pub i e → ∀ j, retained U T j → j < e → pub i j

theorem empty_closed (h : PublicClosed U T pub) :
    Closed U T (B := Empty) (reads pub priv) := by
  rintro i hi e he r (j|x)
  · exact h i hi e he r j
  · cases x

variable [DecidablePred T]

def publicGame : Information (Fin n) where
  source := retained U T
  sees i j := if T i then pub i j else j < i

theorem direct_iff (E : System rank n) :
    (direct U T (reads pub priv)).Wins (embed E) ↔ (publicGame U T pub).Wins E := by
  constructor
  · rintro ⟨play,l,w⟩
    let ext := fun t : Fin n → Tree rank => Sum.elim t (Empty.elim : Empty → Tree rank)
    refine ⟨fun t i => play (ext t) (.inl i),⟨?_,?_⟩,?_⟩
    · exact fun i hi t => l.1 (.inl i) hi _
    · intro i hi t u same
      apply l.2 (.inl i) hi
      rintro (j|x) s v
      · exact same j s v
      · cases x
    · intro t
      exact (holds_map E _ _).mp (w (ext t))
  · rintro ⟨play,l,w⟩
    let rest := fun t : Var n Empty → Tree rank => fun i => t (.inl i)
    refine ⟨fun t => Sum.elim (play (rest t)) Empty.elim,⟨?_,?_⟩,?_⟩
    · rintro (i|x) hi t
      · exact l.1 i hi _
      · cases x
    · rintro (i|x) hi t u same
      · exact l.2 i hi _ _ (fun j s v => same (.inl j) s v)
      · cases x
    · exact fun t => (embed_holds _ _ _).mpr (w _)

theorem public_iff (A : Alphabet rank) (h : PublicClosed U T pub) (E : System rank n) :
    Leading U T (reads pub priv) (embed E) ↔ (publicGame U T pub).Wins E :=
  (closed_iff A (empty_closed U T pub priv h)).trans (direct_iff U T pub priv E)

end JCA.Designated
