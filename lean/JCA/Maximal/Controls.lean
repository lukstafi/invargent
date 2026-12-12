import JCA.Maximal.Example

namespace JCA.Maximal.Example.Controls
open Pattern

def universal (_ : Fin 1) := True
def existential (_ : Fin 1) := False
instance : DecidablePred universal := fun _ => isTrue trivial
instance : DecidablePred existential := fun _ => isFalse id
def trivialRow (_ : Unit) : Constraint rank (Fin 1) := []
def x : Term (Fin 1 ⊕ Nat) := hole (.inl 0)
def u : Term (Fin 1 ⊕ Nat) := hole (.inr 0)
def v : Term (Fin 1 ⊕ Nat) := hole (.inr 1)
def seed : Presentation rank 1 := [⟨x,u⟩]

theorem projects_all (g : Fin 1 → Value) : projects seed g := by
  refine ⟨fun _ => g 0,?_⟩
  simp [Holds,seed,x,u,eval]

theorem invalid : ¬ Valid universal seed := by
  intro ok
  apply Bool.false_ne_true
  exact (check_iff universal [()] trivialRow trivialRow seed alphabet (fun _ => .head _)).mpr
    ⟨ok,fun _ => ⟨⟨_,projects_all (fun _ => a),by simp [trivialRow,Holds]⟩,
      by simp [trivialRow,Holds]⟩⟩

theorem private_before_public :
    (checked universal [()] trivialRow trivialRow a seed).isSome = false ∧
    (maximize universal [()] trivialRow trivialRow a seed).map List.length = some 1 ∧
    maximal existential [()] trivialRow trivialRow a seed = true := by decide

theorem independent_inputs :
    check existential [()] trivialRow trivialRow ([⟨u,v⟩] : Presentation rank 1) = false ∧
    check existential [()] trivialRow trivialRow ([⟨u,lift a⟩] : Presentation rank 1) = false ∧
    check existential [()] trivialRow trivialRow ([⟨x,pair u v⟩] : Presentation rank 1) = true :=
  by decide

theorem inconsistent :
    (maximize existential [()] trivialRow trivialRow a
      ([⟨x,pair x u⟩] : Presentation rank 1)).isSome = false := by decide

theorem impossible :
    (maximize existential [()] trivialRow (fun _ => [⟨hole 0,lift a⟩]) a seed).map List.length =
      some 0 := by decide

def single (_ : Fin 1) := 0
def base : Tree single := .node 0 Fin.elim0
def empty (_ : Empty) : Constraint single (Fin 1) := []
theorem singleton :
    (ranked universal empty empty ([] : Presentation single 1) [] base).map List.length = some 1 :=
  by decide

end JCA.Maximal.Example.Controls
