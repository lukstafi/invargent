import JCA.Maximal.Equations

namespace JCA.Maximal
open Pattern Certificate

variable {S X : Type} {rank : S → Nat} {n : Nat}
  {E : Constraint rank (Fin n ⊕ X)}
  {μ : Fin n ⊕ X → Pattern rank (Fin n ⊕ X)}
  {U : Fin n → Prop}

def privateNames (E : Constraint rank (Fin n ⊕ X)) :=
  (variables E).filterMap fun x => match x with
    | .inl _ => none
    | .inr b => some b

theorem private_used {x : X} (mem : Sum.inr x ∈ variables E) : x ∈ privateNames E :=
  List.mem_filterMap.mpr ⟨_,mem,rfl⟩

def Bare : Pattern rank X → Bool
  | .hole _ => true
  | .node .. => false

/-- Private coordinates are universally quantified before the public
    prefix. They must name distinct bare parameters. No public input
    can share one. Only names actually used by the equations matter. -/
def Free (U : Fin n → Prop) (xs : List X)
    (μ : Fin n ⊕ X → Pattern rank (Fin n ⊕ X)) :=
  ∀ x ∈ xs, Bare (μ (.inr x)) ∧
    (∀ y ∈ xs, μ (.inr x) = μ (.inr y) → x = y) ∧
    ∀ i, U i → μ (.inr x) ≠ μ (.inl i)

theorem different (A : Alphabet rank) : ∃ a b : Tree rank, a ≠ b :=
  ⟨_,_,fun h => A.diff (Tree.node.inj (show
    Tree.node A.first (fun _ => A.base) = Tree.node A.second (fun _ => A.base) from h)).1⟩

theorem free_of_valid (A : Alphabet rank) (mgu : MGU E μ) (ok : Valid U E)
    (xs : List X) : Free U xs μ := by
  classical
  obtain ⟨a,b,ne⟩ := different A
  intro x _
  refine ⟨?_,?_,?_⟩
  · cases e : μ (.inr x) with
    | hole => rfl
    | node g args =>
      obtain ⟨t,avoid⟩ := A.avoid g
      obtain ⟨_,_,win⟩ := ok (fun _ => t)
      have eq := congrFun (mgu.ground (win (fun _ => a))) (.inr x)
      rw [e,eval] at eq
      exact (avoid _ eq.symm).elim
  · intro y _ same
    by_cases h : x = y
    · exact h
    let β := fun t => if t = x then a else b
    obtain ⟨_,_,win⟩ := ok β
    have eq := mgu.ground (win (fun _ => a))
    have qa := congrFun eq (.inr x)
    have qb := congrFun eq (.inr y)
    rw [same] at qa
    have bad : β x = β y := qa.symm.trans qb
    exact (ne (by simpa [β,Ne.symm h] using bad)).elim
  · intro i ui same
    obtain ⟨play,legal,win⟩ := ok (fun _ => a)
    have eq := mgu.ground (win (fun _ => b))
    have qa := congrFun eq (.inr x)
    have qb := congrFun eq (.inl i)
    rw [same] at qa
    exact ne ((qa.symm.trans qb).trans (legal.1 _ _ ui))

theorem holds_congr {g t : Fin n ⊕ X → Tree rank} (ok : Holds E g)
    (agree : ∀ x ∈ variables E, g x = t x) : Holds E t := by
  intro e m
  rw [← congr_eval (θ := g) e.lhs (fun x o => agree x (covered _ e m x (.inl o))),
    ← congr_eval (θ := g) e.rhs (fun x o => agree x (covered _ e m x (.inr o)))]
  exact ok e m

theorem valid_of_free (base : Tree rank) (mgu : MGU E μ)
    (prefixOK : Fresh U (public μ)) (free : Free U (privateNames E) μ) : Valid U E := by
  classical
  intro b
  let own := fun p => ∃ x ∈ privateNames E, μ (.inr x) = hole p
  let ρ := fun p => if h : own p then b h.choose else base
  let play := fun t i => ((public μ) i).eval (assign U (public μ) ρ t)
  refine ⟨play,legal_assign U (public μ) prefixOK ρ,?_⟩
  intro t
  apply holds_congr (mgu.unifies.instances (assign U (public μ) ρ t))
  rintro (i|x) mem
  · rfl
  · have used := private_used mem
    obtain ⟨bare,unique,avoid⟩ := free x used
    cases eq : μ (.inr x) with
    | node => rw [eq] at bare; contradiction
    | hole p =>
      have present : own p := ⟨x,used,eq⟩
      have same : x = present.choose :=
        unique _ present.choose_spec.1 (eq.trans present.choose_spec.2.symm)
      have no : ¬ ∃ i, U i ∧ public μ i = hole p := by
        rintro ⟨i,ui,hi⟩
        exact avoid i ui (eq.trans hi.symm)
      simp only [eval,assign,dif_neg no,ρ,dif_pos present,Sum.elim_inr]
      exact congrArg b same.symm

theorem valid_iff (A : Alphabet rank) (mgu : MGU E μ) :
    Valid U E ↔ Fresh U (public μ) ∧ Free U (privateNames E) μ := by
  constructor
  · intro ok
    have pres : Presents E (public μ) := fun g => Iff.of_eq (congrFun (projects_mgu mgu) g)
    have t := presentation_criterion U (public μ) A
    exact ⟨t.2.mp (t.1.mp ⟨_,E,pres,ok⟩),free_of_valid A mgu ok _⟩
  · exact fun h => valid_of_free A.base mgu h.1 h.2

end JCA.Maximal
