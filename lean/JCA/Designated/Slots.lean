import JCA.Designated.Present

namespace JCA.Designated
open Pattern

variable {S H X : Type} {rank : S → Nat} {n : Nat}
    (U T : Mask n) [DecidablePred T]

/-- Keep one place per original position in each of two blocks. Only
    one copy is live. The unused places are dummy existentials. -/
def slot (i : Fin n) : Fin (n + n) :=
  if T i then ⟨n+i.val,by omega⟩ else ⟨i.val,by omega⟩

theorem inject {i j} (e : slot T i = slot T j) : i = j := by
  unfold slot at e
  split at e <;> split at e <;> simp only [Fin.mk.injEq] at e <;> omega

theorem earlier {i j} (keep : ¬ T i) : slot T j < slot T i ↔ j < i ∧ ¬ T j := by
  unfold slot
  rw [if_neg keep]
  by_cases h : T j
  · rw [if_pos h]
    simp [h]
    omega
  · rw [if_neg h]
    exact ⟨fun lt => ⟨lt,h⟩,And.left⟩

def inputs (j : Fin (n+n)) := ∃ i, retained U T i ∧ slot T i = j

attribute [local instance] finiteExists

instance inputDecision [DecidablePred U] : DecidablePred (inputs U T) :=
  fun _ => by unfold inputs retained; infer_instance

def restrict (Q : Fin (n+n) → Pattern rank H) := fun i => Q (slot T i)

theorem restrict_fresh {Q : Fin (n+n) → Pattern rank H} (ok : JCA.Fresh (inputs U T) Q) :
    Fresh U T (restrict T Q) := by
  intro i hi
  obtain ⟨p,e,avoid⟩ := ok (slot T i) ⟨i,hi,rfl⟩
  exact ⟨p,e,fun j lt keep => avoid _ ((earlier T hi.2).mpr ⟨lt,keep⟩)⟩

noncomputable def expand (base : Tree rank) (P : Fin n → Pattern rank X)
    (j : Fin (n+n)) : Pattern rank X :=
  if h : ∃ i, slot T i = j then P h.choose else lift base

theorem restrict_expand (base : Tree rank) (P : Fin n → Pattern rank X) :
    restrict T (expand T base P) = P := by
  funext i
  have h : ∃ j, slot T j = slot T i := ⟨i,rfl⟩
  simp only [restrict,expand,dif_pos h,inject T h.choose_spec]

theorem expand_fresh (base : Tree rank) {P : Fin n → Pattern rank H} (ok : Fresh U T P) :
    JCA.Fresh (inputs U T) (expand T base P) := by
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨p,e,avoid⟩ := ok i hi
  refine ⟨p,(congrFun (restrict_expand T base P) i).trans e,?_⟩
  intro j lt
  unfold expand
  split
  · rename_i h
    rw [← h.choose_spec] at lt
    obtain ⟨early,keep⟩ := (earlier T hi.2).mp lt
    exact avoid _ early keep
  · exact no_lift _ _

def move (E : Constraint rank (Fin n)) :=
  E.map (Eqn.map fun i => hole (slot T i))

theorem move_holds (E : Constraint rank (Fin n)) (g : Fin (n+n) → Tree rank) :
    Holds (move T E) g ↔ Holds E (fun i => g (slot T i)) := holds_map ..

variable {I : Type} (D C : I → Constraint rank (Fin n))

theorem move_answers (Q : Fin (n+n) → Pattern rank X) :
    Answers (fun i => move T (D i)) (fun i => move T (C i)) (inst Q) ↔
      Answers D C (inst (restrict T Q)) := by
  constructor
  · intro ok i
    obtain ⟨⟨g,⟨θ,h⟩,d⟩,r⟩ := ok i
    refine ⟨⟨_,⟨θ,fun j => h (slot T j)⟩,(move_holds ..).mp d⟩,?_⟩
    rintro t ⟨τ,eq⟩ hd
    rw [funext eq] at hd ⊢
    exact (move_holds ..).mp (r _ ⟨τ,fun _ => rfl⟩ ((move_holds ..).mpr hd))
  · intro ok i
    obtain ⟨⟨g,⟨θ,h⟩,d⟩,r⟩ := ok i
    rw [funext h] at d
    refine ⟨⟨_,⟨θ,fun _ => rfl⟩,(move_holds ..).mpr d⟩,?_⟩
    rintro t ⟨τ,eq⟩ hd
    exact (move_holds ..).mpr (r _ ⟨τ,fun j => eq (slot T j)⟩ ((move_holds ..).mp hd))

theorem transfer (A : Alphabet rank) :
    HasPrefixAnswer (inputs U T) (fun i => move T (D i)) (fun i => move T (C i)) ↔
    ∃ (X : Type) (P : Fin n → Pattern rank X), Fresh U T P ∧ Answers D C (inst P) := by
  rw [prefix_patterns _ A]
  constructor
  · rintro ⟨X,Q,f,h⟩
    exact ⟨X,_,restrict_fresh U T f,(move_answers T D C Q).mp h⟩
  · rintro ⟨X,P,f,h⟩
    have a := (move_answers T D C (expand T A.base P)).mpr
    rw [restrict_expand] at a
    exact ⟨X,_,expand_fresh U T A.base f,a h⟩

end JCA.Designated
