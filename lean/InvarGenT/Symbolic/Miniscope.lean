import InvarGenT.Symbolic.Groups

namespace InvarGenT.Symbolic
open Form
variable {L : Language}

theorem keep_used (xs : List Name) (p : Form L) (w : L.World) (ρ τ : Values L) :
    Holds w (write (used xs p) ρ τ) p ↔ Holds w (write xs ρ τ) p := by
  apply Form.agree
  intro x mem
  simp [write,mem]

def wrap (xs : List Name) (p : Form L) : Form L :=
  match used xs p with
  | [] => p
  | ys => .ex ys p

theorem wrap_iff (xs : List Name) (p : Form L) (w : L.World) (ρ : Values L) :
    Holds w ρ (wrap xs p) ↔ ∃ τ, Holds w (write xs ρ τ) p := by
  have eq := exists_congr (keep_used xs p w ρ)
  rw [← eq]
  unfold wrap
  cases ys : used xs p with
  | nil =>
    have same (τ : Values L) : write [] ρ τ = ρ := by funext x; simp [write]
    simp only [same]
    exact ⟨fun h => ⟨L.base,h⟩,fun h => h.choose_spec⟩
  | cons => exact Iff.rfl

/-- Disjoint groups may pick witnesses independently. The combined
    valuation uses the first group's witness only where that group reads
    a bound variable. -/
theorem independent {xs : List Name} {gs : List (Form L)} (sep : gs.Pairwise (Apart xs))
    (w : L.World) (ρ : Values L) :
    (∀ f ∈ gs, ∃ τ, Holds w (write xs ρ τ) f) ↔ ∃ τ, Holds w (write xs ρ τ) (conj gs) := by
  constructor
  · induction gs with
    | nil => exact fun _ => ⟨L.base,trivial⟩
    | cons p ps ih =>
      obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
      intro each
      obtain ⟨τ,hp⟩ := each p (.head _)
      obtain ⟨σ,hs⟩ := ih tail (fun f m => each f (.tail _ m))
      refine ⟨write (used xs p) σ τ,(holds_conj _ _ _).mpr ?_⟩
      intro f mem
      rcases List.mem_cons.mp mem with rfl | mf
      · refine (Form.agree _ _ ?_).mp hp
        intro x mx
        by_cases h : x ∈ xs <;> simp [write,mx,h]
      · refine (Form.agree _ _ ?_).mp ((holds_conj ..).mp hs f mf)
        intro x mx
        have miss : x ∉ used xs p := fun h => apart f mf x h mx
        simp only [write,if_neg miss]
  · rintro ⟨τ,ok⟩
    exact fun f m => ⟨τ,(holds_conj ..).mp ok f m⟩

def conjuncts : Form L → List (Form L)
  | .top => []
  | .and a b => conjuncts a ++ conjuncts b
  | p => [p]

theorem flatten_iff (w : L.World) (ρ : Values L) (f : Form L) :
    Holds w ρ (conj (conjuncts f)) ↔ Holds w ρ f := by
  induction f with
  | and a b ih jh =>
    rw [conjuncts,holds_conj,List.forall_mem_append,← holds_conj,← holds_conj,ih,jh,holds_and]
  | _ => simp [conjuncts]

def miniscope (sat : Bool) (xs : List Name) (p : Form L) : Form L :=
  if sat then .satEx (used xs p) p else
    conj (((conjuncts p).foldl (addGroup xs) []).map (wrap xs))

theorem mini_iff (w : L.World) (ρ : Values L) (xs : List Name) (p : Form L) :
    Holds w ρ (miniscope false xs p) ↔ Holds w ρ (.ex xs p) := by
  simp only [miniscope,Bool.false_eq_true,if_false,holds_conj,List.forall_mem_map,
    wrap_iff,holds_ex]
  rw [independent (grouped xs (conjuncts p) w ρ).1]
  exact exists_congr fun τ =>
    (grouped xs (conjuncts p) w (write xs ρ τ)).2.trans (flatten_iff ..)

/-- SatEx keeps all conjuncts in a *single* chosen world. Only unused
    names may disappear. -/
theorem sat_mini_iff (w : L.World) (ρ : Values L) (xs : List Name) (p : Form L) :
    Holds w ρ (miniscope true xs p) ↔ Holds w ρ (.satEx xs p) :=
  exists_congr fun v => exists_congr (keep_used xs p v ρ)

end InvarGenT.Symbolic
