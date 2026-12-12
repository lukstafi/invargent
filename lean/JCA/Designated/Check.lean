import JCA.Designated.Escape
import JCA.Maximal.Activation

namespace JCA.Designated
open Pattern

variable {S X B I : Type} {rank : S → Nat} {n : Nat}

theorem branch_iff (D C : I → Constraint rank (Fin n)) (i : I) (E : Matrix rank n B) :
    ((∃ θ, Holds (Maximal.Uniform.joint D E i) θ) ∧
     ∀ θ, Holds (Maximal.Uniform.joint D E i) θ →
       Holds ((C i).map (Eqn.map fun x => hole (.inl x : Var n B))) θ) ↔
    ((∃ g, projects E g ∧ Holds (D i) g) ∧
      ∀ g, projects E g → Holds (D i) g → Holds (C i) g) := by
  have decomp (θ : Var n B → Tree rank) :
      Holds (Maximal.Uniform.joint D E i) θ ↔ Holds E θ ∧ Holds (D i) (fun j => θ (.inl j)) := by
    have h := Maximal.Uniform.joint_iff D E i (fun j => θ (.inl j)) (fun x => θ (.inr x))
    rw [show Sum.elim (fun j => θ (.inl j)) (fun x => θ (.inr x)) = θ from
      funext fun x => by cases x <;> rfl] at h
    exact h
  simp only [decomp,holds_map,eval]
  constructor
  · rintro ⟨⟨θ,ok,d⟩,r⟩
    refine ⟨⟨_,⟨fun x => θ (.inr x),?_⟩,d⟩,?_⟩
    · have eq : Sum.elim (fun j => θ (.inl j)) (fun x => θ (.inr x)) = θ :=
        funext fun x => by cases x <;> rfl
      rwa [eq]
    · rintro g ⟨b,h⟩ hd
      exact r (Sum.elim g b) ⟨h,hd⟩
  · rintro ⟨⟨g,⟨b,v⟩,d⟩,r⟩
    refine ⟨⟨Sum.elim g b,v,d⟩,?_⟩
    rintro θ ⟨h,d⟩
    apply r _ ⟨fun x => θ (.inr x),?_⟩ d
    have eq : Sum.elim (fun j => θ (.inl j)) (fun x => θ (.inr x)) = θ :=
      funext fun x => by cases x <;> rfl
    rwa [eq]

variable [DecidableEq B] [DecidableEq S]

def ordinary (rows : List I) (D C : I → Constraint rank (Fin n)) (E : Matrix rank n B) :=
  rows.all fun i => Decision.check (Maximal.Uniform.joint D E i)
    ((C i).map (Eqn.map fun x => hole (.inl x)))

theorem ordinary_iff (A : Alphabet rank) (rows : List I) (all : ∀ i, i ∈ rows)
    (D C : I → Constraint rank (Fin n)) (E : Matrix rank n B) :
    ordinary rows D C E = true ↔ Answers D C (projects E) := by
  simp only [ordinary,List.all_eq_true,Decision.check_correct A,branch_iff,all,forall_const,Answers]

attribute [local instance] finiteExists

instance decidableSolved [DecidableEq X] (E : Constraint rank X) : Decidable (Solved E) := by
  unfold Solved; infer_instance

def member [DecidableEq X] (x : X) (xs : List X) : Decidable (x ∈ xs) := inferInstance

attribute [local instance] member

instance decidableUses (e : Eqn rank (Var n B)) (i) : Decidable (Uses e i) := by
  unfold Uses Var; infer_instance

variable (U K : Mask n) [DecidablePred U] [DecidablePred K]
    (order : Comparison n) [DecidableRel order]

instance decidableScope (e : Eqn rank (Var n B)) : Decidable (Scoped U K order e) := by
  unfold Scoped; infer_instance

instance decidableOriented (e : Eqn rank (Var n B)) : Decidable (Oriented U K order e) := by
  unfold Oriented; infer_instance

instance decidableStrong (E : Matrix rank n B) : Decidable (Strong U K order E) := by
  unfold Strong; infer_instance

def valid (E : Matrix rank n B) : Bool :=
  Maximal.check U ([] : List Empty) (fun _ => []) (fun _ => []) E

theorem valid_iff (A : Alphabet rank) (E : Matrix rank n B) : valid U E ↔ Valid U E :=
  (Maximal.check_iff U _ (fun _ : Empty => []) (fun _ => []) E A
    (fun i => nomatch i)).trans ⟨And.left,fun v => ⟨v,fun i => nomatch i⟩⟩

def weak (E : Matrix rank n B) :=
  E.all fun e => decide (Scoped U K order e) || valid U [e]

theorem weak_iff (A : Alphabet rank) (E : Matrix rank n B) :
    weak U K order E ↔ Weak U K order E := by
  simp only [weak,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,valid_iff U A,Weak]

def escape (mode : Rule) (E : Matrix rank n B) : Bool :=
  match mode with
  | .weak => weak U K order E
  | .strong => decide (Strong U K order E)
  | .both => weak U K order E && decide (Strong U K order E)

theorem escape_iff (A : Alphabet rank) (mode : Rule) (E : Matrix rank n B) :
    escape U K order mode E ↔ Escape U K order mode E := by
  cases mode <;> simp only [escape,Escape,weak_iff U K order A,Bool.and_eq_true,decide_eq_true_eq]

end JCA.Designated
