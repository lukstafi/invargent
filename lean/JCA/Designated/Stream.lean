import JCA.Designated.Sweep

namespace JCA.Designated.Seed
open Pattern Certificate
open Maximal (Incomparable Public)

variable {S I : Type} {rank : S → Nat} {n : Nat}

theorem least {P : Nat → Prop} (h : ∃ k, P k) : ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
  obtain ⟨k,h⟩ := h
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases old : ∃ j, j < k ∧ P j
    · obtain ⟨j,m,w⟩ := old
      exact ih j m w
    · exact ⟨k,h,fun j m w => old ⟨j,m,w⟩⟩

variable (U K : Mask n) (order : Comparison n) (T : Mask n) [DecidablePred T] (mode : Rule)
    (D C : I → System rank n) (pub : Comparison n) (priv : Mask n)
    [DecidableEq S] [DecidablePred U] [DecidablePred K] [DecidableRel order]
    [DecidableRel pub] [DecidablePred priv] (rows : List I) (a : Tree rank)
    (packing : Packing rank) (batch : Nat → List (Inputs rank n))

theorem one_stage (A : Alphabet rank) (all : ∀ i, i ∈ rows) {k l F G}
    (e : F ∈ sweep U K order T mode D C pub priv rows a packing batch k)
    (f : G ∈ sweep U K order T mode D C pub priv rows a packing batch l)
    (same : Maximal.Above (view F) (view G)) : k = l ∧ F = G := by
  obtain ⟨_,ok,⟨g,m,yes⟩,early⟩ := sweep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all e
  obtain ⟨_,ok',⟨g',m',yes'⟩,early'⟩ := sweep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all f
  have eq : k = l := Nat.le_antisymm
    (Nat.le_of_not_gt fun lt => early _ lt _ m' (same _ yes'))
    (Nat.le_of_not_gt fun lt => early' _ lt _ m (ok'.2 _ ok.1 same _ yes))
  subst l
  have front := Maximal.frontier_spec _ (extends_iff a A)
    (proposals U K order T mode D C pub priv rows a packing batch k)
  exact ⟨rfl,front.unique e f same⟩

theorem antichain (A : Alphabet rank) (k) :
    (sweep U K order T mode D C pub priv rows a packing batch k).Pairwise
      (fun F G => Incomparable (view F) (view G)) :=
  (Maximal.frontier_spec _ (extends_iff a A) _).antichain

variable (A : Alphabet rank) (all : ∀ i, i ∈ rows) (full : ∀ g, ∃ k, g ∈ batch k)

include A all full in
theorem stream_iff (P : Public rank n) :
    (∃ k, ∃ F ∈ sweep U K order T mode D C pub priv rows a packing batch k, view F = P) ↔
      IsMax U K order T mode D C pub priv P := by
  simp only [sweep_iff _ _ _ _ _ _ _ _ _ _ _ _ _ A all]
  refine ⟨fun ⟨_,h,_⟩ => h,?_⟩
  intro h
  obtain ⟨_,Q,rfl⟩ := pattern _ _ _ _ _ _ _ _ _ a h.1
  obtain ⟨k,m⟩ := full (sample a Q)
  have any : ∃ k, ∃ g ∈ batch k, inst Q g := ⟨k,_,m,fun _ => a,fun _ => rfl⟩
  obtain ⟨j,hj,early⟩ := least any
  exact ⟨j,h,hj,fun i lt g m e => early i lt ⟨g,m,e⟩⟩

include A all full in
theorem semidecision :
    (∃ k, sweep U K order T mode D C pub priv rows a packing batch k ≠ []) ↔
      HasLead U K order T mode D C pub priv := by
  constructor
  · rintro ⟨k,nonempty⟩
    obtain ⟨F,m⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨_,_,(sweep_sound _ _ _ _ _ _ _ _ _ _ _ _ _ A all m).1⟩
  · classical
    rintro ⟨B,E,ok⟩
    have admit : Admits U K order T mode D C pub priv (projects E) := ⟨B,E,rfl,ok⟩
    obtain ⟨_,Q,e⟩ := pattern _ _ _ _ _ _ _ _ _ a admit
    have b := maxima U K order T mode D C pub priv rows a Q packing A all
    obtain ⟨G,m,_⟩ := b.dominates _ admit (by rw [e]; exact .refl _)
    obtain ⟨k,_,hit,_⟩ := (stream_iff _ _ _ _ _ _ _ _ _ _ _ _ _ A all full _).mpr (b.maximal m)
    exact ⟨k,List.ne_nil_of_mem hit⟩

end JCA.Designated.Seed
