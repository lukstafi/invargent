import JCA.RationalMGU.Base

namespace JCA.Rational
variable {S X H I : Type} {rank : S → Nat} (P : Presentation rank X H I) (ρ : H → Tree rank)

namespace Presentation

/-- A constructor consumes a path index. A parameter returns the
    observation of its assigned tree at the entire remaining path. -/
def view (i : I) : View S
  | [] =>
    match P.nodes i with
    | .inl h => (ρ h).val []
    | .inr y => some y.1
  | j :: p =>
    match P.nodes i with
    | .inl h => (ρ h).val (j :: p)
    | .inr y => if lt : j < rank y.1 then view (y.2 ⟨j,lt⟩) p else none

theorem unfold_view (i : I) : P.view ρ i = match P.nodes i with
    | .inl h => (ρ h).val
    | .inr ⟨f,args⟩ => layer f (fun j => P.view ρ (args j)) := by
  funext p
  cases p <;> rw [view] <;> cases P.nodes i with
  | inl => rfl
  | inr y => cases y; rfl

/-- Parameters may have an infinite type. Only those at graph leaves
    contribute states to the resulting rational trees. -/
def parameters : List H := P.states.filterMap fun i =>
  match P.nodes i with
  | .inl h => some h
  | .inr _ => none

theorem regular (i : I) : Regular rank (P.view ρ i) := by
  obtain ⟨ts,h⟩ := Classical.skolem.mp (fun j => (ρ j).property)
  let carried := P.parameters.flatMap ts
  have cl := combine P.parameters ts (fun j => (h j).2)
  let xs := P.states.map (P.view ρ) ++ carried
  have mem (j : I) : P.view ρ j ∈ xs :=
    List.mem_append_left _ (List.mem_map.mpr ⟨j,P.cover j,rfl⟩)
  have inherited (t : View S) (m : t ∈ carried) :
      ∃ f args, t = layer (rank := rank) f args ∧ ∀ j, args j ∈ xs := by
    obtain ⟨g,args,eq,ok⟩ := cl _ m
    exact ⟨g,args,eq,fun j => List.mem_append_right _ (ok j)⟩
  refine ⟨xs,mem i,?_⟩
  intro t m
  rcases List.mem_append.mp m with here | other
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp here
    rw [unfold_view]
    cases eq : P.nodes j with
    | inl k =>
      have pk : k ∈ P.parameters := List.mem_filterMap.mpr ⟨j,P.cover j,by rw [eq]⟩
      exact inherited _ (List.mem_flatMap.mpr ⟨k,pk,(h k).1⟩)
    | inr y =>
      obtain ⟨f,args⟩ := y
      exact ⟨f,_,rfl,fun j => mem (args j)⟩
  · exact inherited _ other

def run (i : I) : Tree rank := ⟨P.view ρ i,P.regular ρ i⟩

theorem step : Step P ρ (P.run ρ) := by
  intro i
  apply Subtype.ext
  change P.view ρ i = _
  rw [unfold_view]
  cases P.nodes i with
  | inl => rfl
  | inr y => cases y; rfl

end Presentation

theorem step_exists : ∃ z, Step P ρ z := ⟨_,P.step ρ⟩

theorem inst_iff (v : X → Tree rank) :
    Inst P v ↔ ∃ a, ∀ x, v x = P.run a (P.root x) := by
  constructor
  · rintro ⟨a,z,ok,eq⟩
    rw [step_unique ok (P.step a)] at eq
    exact ⟨a,eq⟩
  · rintro ⟨a,eq⟩
    exact ⟨a,_,P.step a,eq⟩

end JCA.Rational
