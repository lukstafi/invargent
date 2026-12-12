import JCA.LocalSlots.Pins

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

namespace Pins

variable (A : Pins r n) (m : Nat)
local notation "P" => A.program m
local notation "T" => Program.Ty P
local notation "pinG" => Frames.tree (Program.extend P) A.atom
local notation "testG" => (fun j => Frames.tree (Program.extend P) (A.target j))

theorem ground (B : Program r X) (t : Tree r) (θ : H → B.Ty) :
    (B.extend.term (lift t)).eval θ = B.extend.tree t := by
  induction t <;> simp_all [Program.extend,lift,Frames.term,Frames.tree,sub,eval]

theorem embed (B : Program r X) {t u : Tree r} (h : B.extend.tree t = B.extend.tree u) :
    t = u := by
  induction t generalizing u with
  | node s f ih =>
    cases u with
    | node v g =>
      have root := Symbol.original.inj (Tree.node.inj h).1
      subst v
      exact congrArg (Tree.node s) (funext fun j =>
        ih j (congrFun (eq_of_heq (Tree.node.inj h).2) j))

abbrev Answer (H : Type) := Fin m ⊕ Fin n → (P).Term H

def Donors (q : A.Answer m H) (θ : H → T) :=
  ∀ i, (q (.inl i)).eval θ = pinG

def Targets (q : A.Answer m H) (θ : H → T) :=
  ∀ j, (q (.inr j)).eval θ = testG j

def Forces (q : A.Answer m H) :=
  ∀ θ, A.Donors m q θ → ∀ j, (q (.inr j)).eval θ = pinG

theorem left {q : A.Answer m H} (θ : H → T) (d : A.Donors m q θ) :
    (fun x => (q x).eval θ) = (P).introIndices false (fun j => (q (.inr j)).eval θ) := by
  funext x
  rcases x with i|j
  · exact (d i).trans (ground P _ _).symm
  · rfl

theorem right {q : A.Answer m H} (θ : H → T) (d : A.Targets m q θ) :
    (fun x => (q x).eval θ) = (P).introIndices true (fun i => (q (.inl i)).eval θ) := by
  funext x
  rcases x with i|j
  · rfl
  · exact (d j).trans (ground P _ _).symm

theorem accept_iff (q : A.Answer m H) :
    Restricted.Accept P q ↔
      (∃ θ, A.Donors m q θ) ∧ A.Forces m q ∧ (∃ θ, A.Targets m q θ) := by
  constructor
  · intro h
    obtain ⟨g,⟨θ,e⟩,b,s⟩ := (h false).1
    obtain ⟨_,⟨η,f⟩,c,t⟩ := (h true).1
    refine ⟨⟨θ,fun i => (e _).symm.trans ((s _).trans (ground P _ _))⟩,?_,
      ⟨η,fun j => (f _).symm.trans ((t _).trans (ground P _ _))⟩⟩
    intro μ d j
    obtain ⟨_,eq⟩ := (h false).2 _ ⟨μ,fun _ => rfl⟩ _ (A.left m μ d)
    exact (eq j).trans (ground P _ _)
  · rintro ⟨⟨θ,d⟩,force,⟨η,t⟩⟩ (_|_)
    · refine ⟨⟨_,⟨θ,fun _ => rfl⟩,_,congrFun (A.left m θ d)⟩,?_⟩
      rintro g ⟨μ,e⟩ b rfl
      have st := force μ (fun i => (e _).symm.trans (ground P _ _))
      exact ⟨fun _ => (P).R,fun j => (e (.inr j)).trans
        ((st j).trans (ground P _ _).symm)⟩
    · exact ⟨⟨_,⟨η,fun _ => rfl⟩,_,congrFun (A.right m η t)⟩,fun _ _ b _ => ⟨b,fun _ => rfl⟩⟩

end Pins
end JCA.LocalSlots
