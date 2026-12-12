import JCA.Nested.Rigid
import JCA.Certificate.Pool

namespace JCA.Nested
open Pattern

variable {S I : Type} {rank : S → Nat} {n : Nat}
    (U : Fin n → Prop) (D C : I → Constraint rank (Fin n))

/-- List the strongest premise first. The inductive proof constructs
    the template in the opposite order, beginning at the weakest. -/
def Chain (rows : List I) :=
  rows.Pairwise fun i j => ∀ g, Holds (D i) g → Holds (D j) g

def Sentence := ∀ g, ∃ t, Agree U g t ∧ ∀ i, Holds (D i) g → Holds (C i) t

def Test : List I → Prop
  | [] => True
  | i :: rows =>
    (∃ ps qs, Run (D i) ps ∧
      Run ((Certificate.joined C (i :: rows)).map (Eqn.map (compose ps))) qs ∧
      Fixes U (compose qs)) ∧ Test rows

def AllOn (rows : List I) (g : Env rank n) :=
  ∀ i ∈ rows, Holds (D i) g ∧ Holds (C i) g

structure Stages (rows : List I) (σ : Sub rank n) : Prop where
  inputs : Fixes U σ
  solves : ∀ i ∈ rows, ∀ g, Holds (D i) g → Holds (C i) (applyTo σ g)
  fixes : ∀ g, AllOn D C rows g → applyTo σ g = g

variable {U D C} {rows : List I}

theorem pointwise {B : Type} {E : Constraint rank (Fin n ⊕ B)} (base : Tree rank)
    (only : ∀ i, InputOnly U (D i)) (valid : Valid U E) (h : Answers D C (projects E)) :
    Sentence U D C := by
  intro g
  obtain ⟨play,legal,win⟩ := valid (fun _ => base)
  have inputs : Agree U g (play g) := fun j hj => (legal.1 g j hj).symm
  exact ⟨_, inputs, fun i hit =>
    (h i).2 _ ⟨_,win g⟩ (input_substitution (only i) inputs hit)⟩

theorem joined_iff (C : I → Constraint rank (Fin n)) (g : Env rank n) (rows : List I) :
    Holds (Certificate.joined C rows) g ↔ ∀ i ∈ rows, Holds (C i) g := by
  constructor
  · exact fun h i mem e he => h e (List.mem_flatMap.mpr ⟨i,mem,he⟩)
  · intro h e he
    obtain ⟨i,mem,m⟩ := List.mem_flatMap.mp he
    exact h i mem e m

theorem check (A : Alphabet rank) (only : ∀ i, InputOnly U (D i))
    (chain : Chain D rows) (sat : ∀ i, ∃ g, Holds (D i) g) (valid : Sentence U D C) :
    Test U D C rows := by
  induction rows with
  | nil => trivial
  | cons i rows ih =>
    obtain ⟨strong,tail⟩ := List.pairwise_cons.mp chain
    refine ⟨(two_runs A (only i)).mp ⟨sat i,?_⟩,ih tail⟩
    intro g active
    obtain ⟨t,agree,sol⟩ := valid g
    refine ⟨t,agree,(joined_iff ..).mpr ?_⟩
    intro j mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact sol j active
    · exact sol j (strong j h g active)

theorem Test.sat (A : Alphabet rank) (t : Test U D C rows) :
    ∀ i ∈ rows, ∃ g, Holds (D i) g := by
  induction rows with
  | nil => simp
  | cons i rows ih =>
    obtain ⟨⟨_,_,run,_⟩,tail⟩ := t
    intro j mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨_,run.unifies.instances fun _ => A.base⟩
    · exact ih tail j h

/-- Refinement at a stronger row instantiates only the free names of
    the old template. A tuple satisfying all conclusions on this row
    is fixed by both templates, so it remains expressible. -/
theorem stages (A : Alphabet rank) (only : ∀ i, InputOnly U (D i))
    (chain : Chain D rows) (t : Test U D C rows) :
    ∃ σ, Stages U D C rows σ := by
  induction rows with
  | nil =>
    exact ⟨hole,fun _ _ => rfl,by simp,fun _ _ => rfl⟩
  | cons i rows ih =>
    obtain ⟨strong,tail⟩ := List.pairwise_cons.mp chain
    obtain ⟨tested,tests⟩ := t
    obtain ⟨sat,total⟩ := (two_runs A (only i)).mpr tested
    obtain ⟨σ,old⟩ := ih tail tests
    have next : Total U (D i) ((C i).map (Eqn.map σ)) := by
      intro g active
      obtain ⟨θ,agree,hit⟩ := total g active
      have each := (joined_iff ..).mp hit
      have previous : AllOn D C rows θ :=
        fun j mem => ⟨input_substitution (only j) agree (strong j mem g active),each j (.tail _ mem)⟩
      refine ⟨_,agree,(holds_map ..).mpr ?_⟩
      change Holds (C i) (applyTo σ θ)
      rw [old.fixes θ previous]
      exact each _ (.head _)
    obtain ⟨τ,new⟩ := output_template A (only i) sat next
    let ρ : Sub rank n := fun x => (σ x).sub τ
    have compose (g : Env rank n) : applyTo ρ g = applyTo σ (applyTo τ g) := by
      funext j; exact eval_sub _ _ _
    refine ⟨ρ,?_,?_,?_⟩
    · intro j hj
      simp only [ρ,old.inputs j hj,sub,new.inputs j hj]
    · intro j mem g active
      rw [compose]
      rcases List.mem_cons.mp mem with rfl | h
      · exact (holds_map ..).mp (new.solves g active)
      · exact old.solves j h _ (input_substitution (only j) (new.inputs.agree g) active)
    · intro g all
      have past := old.fixes g (fun j mem => all j (.tail _ mem))
      have now := all i (.head _)
      have eq : Holds ((C i).map (Eqn.map σ)) g := by
        apply (holds_map ..).mpr
        change Holds (C i) (applyTo σ g)
        rw [past]
        exact now.2
      rw [compose,new.fixes g now.1 eq,past]

end JCA.Nested

namespace JCA.Nested
open Pattern
variable {S I : Type} {rank : S → Nat} {n : Nat}
    {U : Fin n → Prop} {D C : I → Constraint rank (Fin n)} {rows : List I}

def First (U : Fin n → Prop) := ∀ i, U i → ∀ j, j < i → U j

theorem checked_answer (A : Alphabet rank) (first : First U)
    (all : ∀ i, i ∈ rows) (only : ∀ i, InputOnly U (D i)) (chain : Chain D rows)
    (tested : Test U D C rows) : HasPrefixAnswer U D C := by
  obtain ⟨σ,t⟩ := stages A only chain tested
  apply (prefix_patterns U A D C).mpr
  refine ⟨_,σ,?_,?_⟩
  · intro i hi
    refine ⟨i,t.inputs i hi,?_⟩
    intro j lt occ
    rw [t.inputs j (first i hi j lt)] at occ
    exact (Fin.ne_of_lt lt) (Eq.symm occ)
  · intro i
    obtain ⟨g,hg⟩ := tested.sat A i (all i)
    refine ⟨⟨applyTo σ g,⟨g,fun _ => rfl⟩,input_substitution (only i) (t.inputs.agree g) hg⟩,?_⟩
    rintro φ ⟨θ,eq⟩ active
    have same : φ = applyTo σ θ := funext eq
    rw [same] at active ⊢
    exact t.solves i (all i) θ (input_substitution (only i)
      (fun j hj => ((t.inputs.agree θ) j hj).symm) active)

/-- FSCD thm:chain, including the staged rigid-unification criterion. -/
theorem chain_iff (A : Alphabet rank) (first : First U) (all : ∀ i, i ∈ rows)
    (only : ∀ i, InputOnly U (D i)) (chain : Chain D rows) :
    (HasPrefixAnswer U D C ↔ (∀ i, ∃ g, Holds (D i) g) ∧ Sentence U D C) ∧
    (HasPrefixAnswer U D C ↔ Test U D C rows) := by
  have necessary : HasPrefixAnswer U D C → (∀ i, ∃ g, Holds (D i) g) ∧ Sentence U D C := by
    rintro ⟨_,_,valid,answers⟩
    refine ⟨?_,pointwise A.base only valid answers⟩
    intro i
    obtain ⟨g,_,active⟩ := (answers i).1
    exact ⟨_,active⟩
  have sufficient := checked_answer (C := C) A first all only chain
  have test := fun h : (∀ i, ∃ g, Holds (D i) g) ∧ Sentence U D C =>
    check A only chain h.1 h.2
  exact ⟨⟨necessary,fun h => sufficient (test h)⟩,
    ⟨fun answer => test (necessary answer),sufficient⟩⟩

end JCA.Nested
