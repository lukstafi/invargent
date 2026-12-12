import JCA.Maximal.Canonical

namespace JCA.Maximal.Uniform
open Pattern

variable {S X I : Type} {rank : S → Nat} {n : Nat}
  (U : Fin n → Prop) (rows : List I) (D C : I → Constraint rank (Fin n))
  (E : Constraint rank (Fin n ⊕ X))

def joint (i : I) := E ++ (D i).map (Eqn.map fun x => hole (Sum.inl x))

theorem joint_iff (i : I) (g : Fin n → Tree rank) (b : X → Tree rank) :
    Holds (joint D E i) (Sum.elim g b) ↔ Holds E (Sum.elim g b) ∧ Holds (D i) g := by
  have split {T : Type} {p : T → Prop} {as bs : List T} :
      (∀ e ∈ as ++ bs, p e) ↔ (∀ e ∈ as, p e) ∧ ∀ e ∈ bs, p e := by simp [or_imp,forall_and]
  rw [joint,Holds,split]
  exact and_congr Iff.rfl (holds_map ..)

/-- For activation, public coordinates are existential even when some
    are universal in the separate validity game. -/
theorem active_iff (base : Tree rank) :
    Active D E ↔ ∀ i, Valid (fun _ => False) (joint D E i) := by
  constructor
  · intro h i b
    obtain ⟨g,ok⟩ := h i b
    exact ⟨fun _ => g,⟨fun _ _ h => h.elim,fun _ _ _ _ _ => rfl⟩,
      fun _ => (joint_iff D E i g b).mpr ok⟩
  · intro h i b
    obtain ⟨_,_,play⟩ := h i b
    exact ⟨_,(joint_iff ..).mp (play (fun _ => base))⟩

variable [DecidablePred U] [DecidableEq S] [DecidableEq X]

def check : Bool :=
  Maximal.check U rows D C E && rows.all fun i =>
    Maximal.check (fun _ => False) ([] : List Empty) (fun _ => []) (fun _ => []) (joint D E i)

theorem check_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) :
    check U rows D C E = true ↔ Success U D C E := by
  have vacuous : ∀ i : Empty, i ∈ ([] : List Empty) := fun i => nomatch i
  rw [check,Bool.and_eq_true,Maximal.check_iff U rows D C E A all,List.all_eq_true,
    Success,active_iff _ _ A.base,← and_assoc]
  apply and_congr Iff.rfl
  constructor
  · intro ok i
    exact ((Maximal.check_iff _ _ _ _ _ A vacuous).mp (ok i (all i))).1
  · intro ok i _
    exact (Maximal.check_iff _ _ _ _ _ A vacuous).mpr ⟨ok i,fun j => nomatch j⟩

def accepts (P : Tuple rank n X) : Bool := check U rows D C (emit P)

theorem accepts_iff (A : Alphabet rank) (all : ∀ i, i ∈ rows) (P : Tuple rank n X) :
    accepts U rows D C P = true ↔ Accepted U D C (inst P) := by
  rw [accepts,check_iff _ _ _ _ _ A all,canonical P A]

end JCA.Maximal.Uniform
