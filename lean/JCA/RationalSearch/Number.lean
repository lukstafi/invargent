import JCA.RationalSearch.Answers

namespace JCA.RationalSearch
open Rational
variable {S X I : Type} {rank : S → Nat} {n : Nat}

/-- A numbered finite presentation. There is room for one distinct
    residual parameter per state. -/
abbrev Trial (rank : S → Nat) (X : Type) (n : Nat) :=
  (X → Fin n) × (Fin n → Fin n ⊕ Layer rank n)

def present (t : Trial rank X n) : Presentation rank X (Fin n) (Fin n) :=
  ⟨t.2,t.1,(range n).items,(range n).complete⟩

def trials [DecidableEq X] (rank : S → Nat) (ss : Cover S) (xs : Cover X) (n : Nat) :
    Cover (Trial rank X n) where
  items := (tables xs (range n)).items.flatMap fun root =>
    (arrays n ((range n).sum (layers rank ss n))).items.map fun step => (root,step)
  complete := by
    rintro ⟨root,step⟩
    exact List.mem_flatMap.mpr ⟨root,(tables _ _).complete _,
      List.mem_map.mpr ⟨step,(arrays _ _).complete _,rfl⟩⟩

variable (P : Presentation rank X I I) (num : I → Fin n) (get : Fin n → I)

def number : Trial rank X n :=
  (num ∘ P.root,fun i => match P.nodes (get i) with
    | .inl h => .inl (num h)
    | .inr ⟨f,args⟩ => .inr ⟨f,num ∘ args⟩)

/-- No injectivity of the list enumeration is required. The first
    occurrence of each state suffices. -/
theorem number_iff (inv : ∀ i, get (num i) = i) (v : X → Rational.Tree rank) :
    Inst (present (number P num get)) v ↔ Inst P v := by
  constructor
  · rintro ⟨ρ,z,ok,eq⟩
    refine ⟨ρ ∘ num,z ∘ num,?_,eq⟩
    intro i
    change z (num i) = _
    rw [ok]
    simp only [present,number,inv]
    cases P.nodes i with
    | inl => rfl
    | inr a => cases a; rfl
  · rintro ⟨ρ,z,ok,eq⟩
    refine ⟨ρ ∘ get,z ∘ get,?_,?_⟩
    · intro i
      change z (get i) = _
      rw [ok]
      simp only [present,number]
      cases P.nodes (get i) with
      | inl h => exact congrArg ρ (inv h).symm
      | inr a =>
        obtain ⟨f,args⟩ := a
        apply congrArg (Rational.Tree.node f)
        exact funext fun j => congrArg z (inv (args j)).symm
    · intro x
      simp only [Function.comp_apply,present,number,inv,eq]

theorem numbered :
    ∃ t : Trial rank X P.states.length, ∀ v, Inst (present t) v ↔ Inst P v := by
  classical
  let code := fun i => (⟨_,List.idxOf_lt_length (P.cover i)⟩ : Fin P.states.length)
  exact ⟨number P code P.states.get,number_iff P code _ (fun i => recover (P.cover i))⟩

end JCA.RationalSearch
