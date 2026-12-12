import InvarGenT.Lattice.Syntax

namespace InvarGenT.Lattice
open Symbolic SortModel
variable {p : Order}

def Satisfiable (es : List (Edge p)) :=
  ∃ a : Model p, a.Negative ∧ ∃ ρ, Satisfies a ρ es

def Entails (es : List (Edge p)) (e : Edge p) :=
  ∀ a : Model p, a.Negative → ∀ ρ, Satisfies a ρ es → e.holds a ρ

def compile (es : List (Edge p)) : p.Formula :=
  Form.conj (es.map fun e => Form.atom e.compile)

def entails (es : List (Edge p)) (e : Edge p) : p.Formula :=
  .imp (es.map Edge.compile) (.atom e.compile)

def sat (es : List (Edge p)) := p.finite.model (compile es)
def valid (es : List (Edge p)) (e : Edge p) := p.accept (entails es e)

theorem compile_iff (es : List (Edge p)) (w : p.World) (ρ : Values p.model.language) :
    Form.Holds w ρ (compile es) ↔ Satisfies (p.powerset w) ρ es := by
  simp only [compile,Form.holds_conj,List.forall_mem_map,Satisfies]
  exact forall_congr' fun e => forall_congr' fun _ => e.compile_iff w ρ

theorem compiled (es : List (Edge p)) (e : Edge p) :
    valid es e ↔ ∀ w ρ, Satisfies (p.powerset w) ρ es → e.holds (p.powerset w) ρ := by
  rw [valid,p.accept_iff]
  simp only [entails,Safe,true_and,Form.holds_imp,atoms,List.forall_mem_map,Satisfies]
  exact forall_congr' fun w => forall_congr' fun ρ =>
    imp_congr (forall_congr' fun f => forall_congr' fun _ => f.compile_iff w ρ)
      (e.compile_iff w ρ)

theorem preserves (a : Model p) (ρ : Name → a.d.V) {es : List (Edge p)}
    (ok : Satisfies a ρ es) {xs : List a.d.V} (s : a.Projection xs)
    (cover : ∀ y ∈ es.flatMap (Edge.sites a ρ), y ∈ xs) :
    Satisfies (p.powerset (a.world s.extra)) (fun x => s.proj (ρ x)) es := by
  intro e m
  apply (e.compile_iff _ _).mp
  rw [e.commute a ρ s (fun y hy => cover y (List.mem_flatMap.mpr ⟨e,m,hy⟩))]
  exact s.mono (ok e m)

theorem sat_iff (es : List (Edge p)) : sat es ↔ Satisfiable es := by
  rw [sat,Finite.model_iff]
  constructor
  · rintro ⟨w,ρ,h⟩
    exact ⟨_,p.negative w,ρ,(compile_iff _ w ρ).mp h⟩
  · rintro ⟨a,neg,ρ,h⟩
    obtain ⟨c,hc⟩ := a.some_cut (es.flatMap (Edge.sites a ρ))
    let s := Model.Projection.mkFrom neg c hc
    exact ⟨a.world s.extra,_,(compile_iff ..).mpr (preserves a ρ h s (fun _ m => m))⟩

/-- The principal cuts keep the full premise true. The extra cut
    witnesses the failed conclusion. -/
theorem valid_iff (es : List (Edge p)) (e : Edge p) : valid es e ↔ Entails es e := by
  rw [compiled]
  constructor
  · intro h a neg ρ ok
    apply Classical.byContradiction
    intro bad
    obtain ⟨c,hc,yes,no⟩ :=
      a.select (e.sites a ρ ++ es.flatMap (Edge.sites a ρ)) bad
    let s := Model.Projection.mkFrom neg c hc
    have pre := preserves a ρ ok s (fun _ m => List.mem_append_right _ m)
    have hit := (e.compile_iff _ _).mpr (h _ _ pre)
    exact s.separates yes no ((e.commute a ρ s (fun _ m => List.mem_append_left _ m)).mp hit)
  · exact fun h w => h _ (p.negative w)

end InvarGenT.Lattice
