import JCA.Designated.Promote
import JCA.Certificate.Common

namespace JCA.Designated.Ports
open Pattern Certificate

variable {S B : Type} {rank : S → Nat} {n : Nat}
  {U K T : Mask n} {E : Matrix rank n B}
  {r k : Fin n} {D C : System rank n}

def Independent (U T : Mask n) (r i : Fin n) :=
  ¬ T i ∧ i ≠ r ∧ (U i ∨ ¬ r < i)

structure Guarded (U T : Mask n) (D C : System rank n) (r k : Fin n) : Prop where
  retained : retained U T r
  premise : InputOnly (Independent U T r) D
  observation : ∃ g args, Eqn.mk (hole k) (node g args) ∈ C ∧ occurs r (node g args)

def μRows (μ : Var n B → Pattern rank (Var n B)) (t : Var n B → Tree rank)
    (i : Fin n) := (μ (.inl i)).eval t

variable {μ : Var n B → Pattern rank (Var n B)}

/-- The tag remains free at a joint ordinary witness. This proof does
    not require the other projection coordinates to be ground. -/
theorem vary_tag (A : Alphabet rank) (win : Trailing U T E) (mgu : MGU E μ)
    (src : retained U T r) (inside : InputOnly (Independent U T r) D)
    {t} (active : Holds D (μRows μ t)) :
    ∃ p, μ (.inl r) = hole p ∧
      ∀ s, (∀ x, x ≠ p → t x = s x) → Holds D (μRows μ s) := by
  have scope := Information.necessary A mgu win
  obtain ⟨p,eq,unique,visible⟩ := scope (.inl r) src
  refine ⟨p,eq,?_⟩
  intro s agree
  apply input_substitution inside _ active
  intro i hi
  apply congr_eval
  intro x occ
  apply agree
  rintro rfl
  by_cases input : U i
  · have source : retained U T i := ⟨input,hi.1⟩
    obtain ⟨q,h,_⟩ := scope (.inl i) source
    rw [h] at occ
    exact hi.2.1 (Sum.inl.inj (unique _ source (h.trans (congrArg hole (Eq.symm occ))))).symm
  · have seen : T i ∨ r < i := visible (.inl i) (fun h => input h.1) occ
    exact (hi.2.2.resolve_left input) (seen.resolve_left hi.1)

/-- A coordinate forced to be a compound observation of the varying
    tag cannot be a free parameter, even if the guard restricts it on
    every ordinary active row. -/
theorem compound (A : Alphabet rank) (win : Trailing U T E) (mgu : MGU E μ)
    (guard : Guarded U T D C r k)
    (active : ∃ t, projects E t ∧ Holds D t)
    (relevant : ∀ t, projects E t → Holds D t → Holds C t) :
    ∀ q, μ (.inl k) ≠ hole q := by
  classical
  obtain ⟨t,⟨β,h⟩,d⟩ := active
  let θ := Sum.elim t β
  have original : μRows μ θ = t := funext fun i => congrFun (mgu.ground h) (.inl i)
  rw [← original] at d
  obtain ⟨p,eq,free⟩ := vary_tag A win mgu guard.retained guard.premise d
  obtain ⟨g,args,member,occ⟩ := guard.observation
  let ρ := fun a x => if x = p then a else θ x
  let row := fun a => μRows μ (ρ a)
  have exposes (a) : row a r = a := by simp [row,μRows,eq,eval,ρ]
  have holds (a) : projects E (row a) := by
    refine ⟨fun b => (μ (.inr b)).eval (ρ a),(mgu.instances _).mpr ⟨ρ a,?_⟩⟩
    rintro (i|b) <;> rfl
  have shows (a) : row a k = (node g args).eval (row a) :=
    relevant _ (holds a) (free _ (fun _ ne => (if_neg ne).symm)) _ member
  intro q bare
  by_cases same : q = p
  · subst q
    obtain ⟨a,bad⟩ := A.avoid g
    have equal : row a k = a := by simp [row,μRows,bare,eval,ρ]
    exact bad _ (equal.symm.trans (shows a))
  · obtain ⟨a,b,ne⟩ := Maximal.different A
    have equal : row a k = row b k := by simp [row,μRows,bare,eval,ρ,same]
    have hit := recover occ ((shows a).symm.trans (equal.trans (shows b)))
    rw [exposes,exposes] at hit
    exact ne hit

theorem defined (A : Alphabet rank) (win : Trailing U T E) (solved : Solved E)
    (guard : Guarded U T D C r k)
    (active : ∃ t, projects E t ∧ Holds D t)
    (relevant : ∀ t, projects E t → Holds D t → Holds C t) :
    some (.inl k) ∈ E.map head? := by
  classical
  have sat : ∃ t, Holds E t := by
    obtain ⟨t,⟨b,h⟩,_⟩ := active
    exact ⟨_,h⟩
  obtain ⟨V,mgu⟩ := (satisfiable_iff A.base).mp sat
  cases eq : V (.inl k) with
  | hole x => exact (compound A win mgu guard active relevant x eq).elim
  | node g args =>
    obtain ⟨a,bad⟩ := A.avoid g
    obtain ⟨t,h,f⟩ := solved_assign solved (fun _ => a)
    exact Classical.byContradiction fun no => bad _ (by
      have same := congrFun (mgu.ground h) (.inl k)
      rw [eq,f _ no] at same
      exact same.symm)

end JCA.Designated.Ports
