import InvarGenT.Multi.Extrema

/- In the order of unconditional term inequalities, generators are
   both join-prime and meet-prime. Test just one extremal point. -/
namespace InvarGenT.Lattice.Multi
variable {p : Order}

theorem Reading.live_nil (r : Reading) : r.Live ([] : List (Edge p)) := by
  refine ⟨p.powerset p.empty,?_,fun _ => (p.powerset p.empty).d.bot,by simp [Satisfies]⟩
  cases r with
  | finiteJoins => exact p.negative _
  | pairs => exact (p.powerset _).binary_of_negative (p.negative _)

theorem Task.unconditional {D : Task p} (nil : D.pre = []) (r : Reading) (t : Terms p) :
    D.Works r t ↔ ∀ e ∈ D.goals, AlwaysLe (D.subst t e.left) (D.subst t e.right) := by
  rw [← D.local_iff (nil ▸ r.live_nil) t]
  constructor
  · intro good e me
    apply always_le
    intro v
    apply (D.inst_iff v.atBit v.env t e).mpr
    exact good v (by simp [nil,Point.satisfies,Satisfies]) e me
  · intro h v _ e me
    apply (D.inst_iff ..).mp
    exact h _ me v.atBit v.env

namespace AlwaysLe

variable {l m u : Tree p} {i j : Fin p.k}

theorem refl (l : Tree p) : AlwaysLe l l := fun a _ => a.d.refl _
theorem trans (lm : AlwaysLe l m) (mu : AlwaysLe m u) : AlwaysLe l u :=
  fun a ρ => a.d.trans (lm a ρ) (mu a ρ)

theorem join_left : AlwaysLe (.join l m) u ↔ AlwaysLe l u ∧ AlwaysLe m u := by
  simp only [AlwaysLe,Tree.eval,DL.upper,forall_and]

theorem meet_right : AlwaysLe l (.meet m u) ↔ AlwaysLe l m ∧ AlwaysLe l u := by
  simp only [AlwaysLe,Tree.eval,DL.lower,forall_and]

theorem gen_iff : AlwaysLe (.gen i) (.gen j) ↔ p.le i j :=
  ⟨fun h => (p.faithful p.empty i j i.isLt j.isLt).mp
    (h (p.powerset p.empty) (fun _ => (p.powerset p.empty).d.bot)),
    fun h a _ => a.order _ i.isLt _ j.isLt h⟩

def first (i : Fin p.k) : Point p :=
  ⟨⟨bits p.k (p.le i), by
    intro x y h
    simp only [read_bits x.isLt,read_bits y.isLt]
    exact fun m => p.trans _ i.isLt _ x.isLt _ y.isLt m h⟩, fun _ => false⟩

def last (i : Fin p.k) : Point p :=
  ⟨⟨bits p.k (fun x => !p.le x i), by
    intro x y h
    simp only [read_bits x.isLt,read_bits y.isLt,Bool.not_eq_true']
    exact fun m => Bool.eq_false_iff.mpr fun no =>
      Bool.eq_false_iff.mp m (p.trans _ x.isLt _ y.isLt _ i.isLt h no)⟩, fun _ => true⟩

theorem gen_left : AlwaysLe (.gen i) u ↔ (first i).val u := by
  constructor
  · intro h
    apply h (first i).atBit (first i).env
    change (bits p.k (p.le i)).getMsbD i
    rw [read_bits i.isLt]
    exact p.refl _ i.isLt
  · intro h
    apply always_le
    intro v yes
    refine Point.up (scope:=u.reads) ⟨?_,fun _ _ m => by contradiction⟩ (fun _ m => m) h
    intro j m
    exact v.w.property i j (by simpa [first,j.isLt] using m) yes

theorem gen_right : AlwaysLe l (.gen i) ↔ ¬ (last i).val l := by
  constructor
  · intro h yes
    have no := h (last i).atBit (last i).env yes
    change (bits p.k (fun x => !p.le x i)).getMsbD i at no
    simp [i.isLt,p.refl _ i.isLt] at no
  · intro h
    apply always_le
    intro v yes
    apply Classical.byContradiction
    intro no
    apply h
    refine Point.up (scope:=l.reads) ⟨?_,fun _ _ _ => rfl⟩ (fun _ m => m) yes
    intro j m
    change (bits p.k (fun x => !p.le x i)).getMsbD j
    rw [read_bits j.isLt,Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun cmp => no (v.w.property j i cmp m)

theorem gen_join : AlwaysLe (.gen i) (.join l m) ↔
    AlwaysLe (.gen i) l ∨ AlwaysLe (.gen i) m := by
  simp only [gen_left]
  exact Iff.of_eq (Bool.or_eq_true ((first i).val l) ((first i).val m))

theorem meet_gen : AlwaysLe (.meet l m) (.gen i) ↔
    AlwaysLe l (.gen i) ∨ AlwaysLe m (.gen i) := by
  simp only [gen_right]
  change ¬ ((last i).val l && (last i).val m) = true ↔ _
  simp only [Bool.and_eq_true]
  cases (last i).val l <;> cases (last i).val m <;> decide

end AlwaysLe
end InvarGenT.Lattice.Multi
