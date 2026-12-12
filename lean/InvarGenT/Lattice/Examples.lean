import InvarGenT.Lattice.Conflicts
import InvarGenT.Lattice.Capture
import InvarGenT.Symbolic.Strengthen

namespace InvarGenT.Lattice.Search.Examples
open Symbolic

abbrev plain := discrete 0
def complement : List (Edge plain) :=
  [⟨.meet (.name 0) (.name 1),.bot⟩,⟨.top,.join (.name 0) (.name 1)⟩]

/-- Bitvectors admit a Boolean complement for every argument. -/
def asBits : plain.Formula := .all [0] (.ex [1] (compile complement))

theorem pointwise : ∀ w ρ, asBits.Holds w ρ := plain.valid (by decide)

theorem strengthened : ¬∀ w ρ, (strengthen (fun _ => true) asBits).Holds w ρ :=
  plain.invalid (by decide) (by decide)

theorem no_complement : ¬ExistsTerm [] complement 1 [0] := by
  rw [← fast_iff]
  decide

theorem explicit_conflict : Conflict [] complement 1 [0] := by
  let u : Point plain := ⟨plain.empty,fun _ => false⟩
  let v : Point plain := ⟨plain.empty,fun _ => true⟩
  exact ⟨u,v,⟨fun _ h => h,by simp [u]⟩,by simp [Point.satisfies,Satisfies],
    by simp [Point.satisfies,Satisfies],by rw [← Point.check_iff]; decide,
    by rw [← Point.check_iff]; decide⟩

/-- The only in-scope value needed is the original argument. -/
def identity : List (Edge plain) := [⟨.name 0,.name 1⟩,⟨.name 1,.name 0⟩]

theorem visible : ExistsTerm [] identity 1 [0] := by
  refine ⟨.name 0,by simp [Tree.InScope,Tree.reads],?_⟩
  intro a _ ρ _ e m
  simp [identity] at m
  rcases m with rfl | rfl <;> exact a.d.refl (ρ 0)
theorem late : ¬ExistsTerm [] identity 1 [] := by rw [← fast_iff]; decide

/-- Three copies of v ≤ h and scope [v] need two samples and one
    positive clause. The original h still matters if the premise reads it. -/
theorem repeated_input :
    let e : Edge plain := ⟨.name 0,.name 1⟩
    let gs := [e,e,e]
    coordinates [] gs 1 [0] = [0] ∧
    (positives [] gs 1 [0]).length = 1 ∧
    candidate [] gs 1 [0] = candidate [] [e] 1 [0] ∧
    (coordinates [e] gs 1 [0]).length = 2 := by decide

def relay : Order where
  k := 4
  le i j := (i == j) || (i < 2 && j ≥ 2)
  refl := by simp
  trans := by simp; intros; omega

def dev : Tree relay := .gen ⟨0,by decide⟩
def ops : Tree relay := .gen ⟨1,by decide⟩
def lead : Tree relay := .gen ⟨2,by decide⟩
def sre : Tree relay := .gen ⟨3,by decide⟩

def between : List (Edge relay) :=
  [⟨dev,.name 0⟩,⟨ops,.name 0⟩,⟨.name 0,lead⟩,⟨.name 0,sre⟩]

theorem via_join : Works [] between 0 (.join dev ops) := by
  intro a _ ρ _ e m
  simp [between] at m
  rcases m with rfl | rfl | rfl | rfl
  · exact a.d.joinL ..
  · exact a.d.joinR ..
  · exact (a.d.upper ..).mpr ⟨a.order 0 (by decide) 2 (by decide) rfl,
      a.order 1 (by decide) 2 (by decide) rfl⟩
  · exact (a.d.upper ..).mpr ⟨a.order 0 (by decide) 3 (by decide) rfl,
      a.order 1 (by decide) 3 (by decide) rfl⟩

theorem relay_synthesized : (quick [] between 0 []).isSome :=
  (fast_iff ..).mpr ⟨_,by simp [Tree.InScope,Tree.reads,dev,ops],via_join⟩

end InvarGenT.Lattice.Search.Examples
