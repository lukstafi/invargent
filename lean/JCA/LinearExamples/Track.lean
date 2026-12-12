import JCA.LinearExamples.Question

namespace JCA.LinearExamples
open Pattern Restricted
variable {S X H K B : Type} {rank : S → Nat}

def Protect (es : Samples rank X B) (P : X → Pattern rank H) (M : List (Pattern rank H)) :=
  ∀ {K : Type} (f : Pattern rank H → Pattern rank K),
    (∀ ρ, ∃ σ, Keeps M f ρ σ) → Covers es (inst (f ∘ P))

theorem track_one (base : Tree rank) (xs : Programs.Roster X) (e : X → Pattern rank B)
    (P : X → Pattern rank H) (nd : Linear xs.items e)
    (ok : ∃ v, inst P v ∧ inst e v) :
    ∃ M, M.length ≤ weight xs.items e ∧ Protect [e] P M := by
  obtain ⟨v,⟨ρ,h⟩,seen⟩ := ok
  have good (x) : Sees (e x) ((P x).eval ρ) := by
    rw [← h]
    exact (inst_iff base xs e nd v).mp seen x
  obtain ⟨parts,tr⟩ := Classical.skolem.mp fun x => scan _ _ _ (good x)
  refine ⟨xs.items.flatMap parts,gather _ _ _ (fun x => (tr x).1),?_⟩
  intro K f keep g m
  obtain rfl := List.mem_singleton.mp m
  obtain ⟨σ,kept⟩ := keep ρ
  refine ⟨fun x => (f (P x)).eval σ,⟨σ,fun _ => rfl⟩,(inst_iff base xs _ nd _).mpr ?_⟩
  intro x
  apply (tr x).2 f σ
  exact kept.smaller fun p h => List.mem_flatMap.mpr ⟨x,xs.complete x,h⟩

theorem track (base : Tree rank) (xs : Programs.Roster X)
    {es : Samples rank X B} {P : X → Pattern rank H}
    (nd : Independent xs.items es) (ok : Covers es (inst P)) :
    ∃ M, M.length ≤ volume xs.items es ∧ Protect es P M := by
  induction es with
  | nil =>
    exact ⟨[],Nat.zero_le _,fun _ _ _ mem => by cases mem⟩
  | cons e es ih =>
    obtain ⟨a,al,one⟩ := track_one base xs e P (nd e (.head _)) (ok e (.head _))
    obtain ⟨b,bl,more⟩ := ih (fun t m => nd t (.tail _ m)) (fun t m => ok t (.tail _ m))
    refine ⟨a ++ b,?_,?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add al bl
    intro K f keep g m
    rcases List.mem_cons.mp m with rfl|h
    · exact one f (fun ρ => (keep ρ).imp fun _ k =>
        k.smaller fun _ r => List.mem_append_left _ r) _ (.head _)
    · exact more f (fun ρ => (keep ρ).imp fun _ k =>
        k.smaller fun _ r => List.mem_append_right _ r) g h

end JCA.LinearExamples
