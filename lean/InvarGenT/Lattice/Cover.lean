import InvarGenT.Lattice.PairDecision

namespace InvarGenT.Lattice.Pair
variable {p : Order}

/-- Outside the principal up-set of i, two generators suffice to
    dominate every generator remaining. Either position may be empty. -/
def Covers (p : Order) (i : Fin p.k) :=
  ∃ j l : Slot p, excluded (p := p) (i,j,l) ∧
    ∀ m : Fin p.k, ¬p.le i m → hit (p := p) m j ∨ hit (p := p) m l

theorem hit_le (a : Model p) (ρ : Name → a.d.V) (m : Fin p.k) (s : Slot p)
    (h : hit (p := p) m s) : a.d.le (a.g m) ((term s).eval a ρ) := by
  cases s with
  | none => contradiction
  | some j => exact a.order _ m.isLt _ j.isLt h

theorem sup_le (a : Model p) (x : a.d.V) (js : List Nat)
    (h : ∀ j ∈ js, a.d.le (a.g j) x) : a.d.le (a.d.sup a.g js) x := by
  induction js with
  | nil => exact a.d.least _
  | cons j js ih =>
    exact (a.d.upper ..).mpr ⟨h j (.head _),ih fun _ m => h _ (.tail _ m)⟩

theorem sufficient (cv : ∀ i, Covers p i) (a : Model p) (h : a.Binary) : a.Negative := by
  intro i hi js valid le
  obtain ⟨j,l,ex,all⟩ := cv ⟨i,hi⟩
  apply Classical.byContradiction
  intro no
  let ρ : Name → a.d.V := fun _ => a.d.bot
  apply (binary_iff _ ρ).mp h (⟨i,hi⟩,j,l) ex
  apply a.d.trans le
  apply sup_le
  intro m mem
  have ok := all ⟨m,valid _ mem⟩ (fun y => no ⟨m,mem,y⟩)
  cases ok with
  | inl hl => exact a.d.trans (hit_le a ρ _ j hl) (a.d.joinL ..)
  | inr hr => exact a.d.trans (hit_le a ρ _ l hr) (a.d.joinR ..)

theorem small (hk : p.k ≤ 3) (i : Fin p.k) : Covers p i := by
  let xs := Model.missing p i
  have bound : xs.length < p.k := by
    apply Nat.lt_of_not_ge
    intro big
    have eq : xs = List.range p.k := List.filter_sublist.eq_of_length_le (by simpa using big)
    have mem : i.val ∈ xs := eq.symm ▸ List.mem_range.mpr i.isLt
    exact (Model.mem_missing.mp mem).2 (p.refl i i.isLt)
  have atMost : xs.length ≤ 2 := by omega
  have all (m : Nat) : m ∈ xs ↔ m < p.k ∧ ¬p.le i m := Model.mem_missing
  clear bound
  generalize xs = ys at atMost all
  cases ys with
  | nil => exact ⟨none,none,rfl,fun m no => by cases (all m).mpr ⟨m.isLt,no⟩⟩
  | cons j js =>
    obtain ⟨hj,nj⟩ := (all j).mp (.head _)
    cases js with
    | nil =>
      refine ⟨some ⟨j,hj⟩,none,by simp [excluded,hit,nj],fun m no => .inl ?_⟩
      have eq := List.mem_singleton.mp ((all m).mpr ⟨m.isLt,no⟩)
      exact (show p.le m j by rw [eq]; exact p.refl _ hj)
    | cons l ls =>
      obtain ⟨hl,nl⟩ := (all l).mp (.tail _ (.head _))
      cases ls with
      | cons => simp at atMost
      | nil =>
        refine ⟨some ⟨j,hj⟩,some ⟨l,hl⟩,by simp [excluded,hit,nj,nl],fun m no => ?_⟩
        have mem := (all m).mpr ⟨m.isLt,no⟩
        simp at mem
        change p.le m j ∨ p.le m l
        rcases mem with rfl | rfl <;> simp [p.refl _ m.isLt]

end InvarGenT.Lattice.Pair
