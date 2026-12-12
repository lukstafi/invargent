import InvarGenT.Lattice.Cover

namespace InvarGenT.Lattice.Pair
variable {p : Order}

def double (p : Order) (r m : Fin p.k) : Point p where
  w := ⟨bits p.k (fun j => p.le r j || p.le m j),by
    intro i j h
    simp only [read_bits i.isLt,read_bits j.isLt,Bool.or_eq_true]
    exact Or.imp (fun a => p.trans _ r.isLt _ i.isLt _ j.isLt a h)
      (fun a => p.trans _ m.isLt _ i.isLt _ j.isLt a h)⟩
  env _ := false

theorem value (r m j : Fin p.k) :
    (double p r m).w.val.getMsbD j = (p.le r j || p.le m j) := read_bits j.isLt _

theorem avoids (r m : Fin p.k) (s : Slot p) (h : ¬hit (p := p) r s)
    (g : ¬hit (p := p) m s) : (double p r m).val (term s) = false := by
  cases s with
  | none => rfl
  | some j =>
    change (double p r m).w.val.getMsbD j = false
    rw [value]
    exact Bool.or_eq_false_iff.mpr ⟨Bool.eq_false_iff.mpr h,Bool.eq_false_iff.mpr g⟩

theorem misses (r m : Fin p.k) (j l : Slot p)
    (ex : excluded (p := p) (r,j,l)) (other : excluded (p := p) (m,j,l)) :
    ¬(edge (p := p) (r,j,l)).holds (double p r m).atBit (double p r m).env := by
  simp only [excluded,Bool.not_eq_true',Bool.or_eq_false_iff] at ex other
  change ¬((double p r m).w.val.getMsbD r →
    ((double p r m).val (term j) || (double p r m).val (term l)) = true)
  rw [value,avoids _ _ j (Bool.eq_false_iff.mp ex.1) (Bool.eq_false_iff.mp other.1),
    avoids _ _ l (Bool.eq_false_iff.mp ex.2) (Bool.eq_false_iff.mp other.2)]
  simp [p.refl _ r.isLt]

def Covered (p : Order) (i : Fin p.k) (v : Point p) :=
  v.w.val.getMsbD i → ∃ m : Fin p.k, ¬p.le i m ∧ v.w.val.getMsbD m

theorem hit_mono {r i : Fin p.k} (h : p.le r i) {s : Slot p} :
    hit (p := p) i s → hit (p := p) r s := by
  cases s with
  | none => exact id
  | some j => exact fun g => p.trans _ r.isLt _ i.isLt _ j.isLt h g

theorem fill {i : Fin p.k} (bad : ¬Covers p i) (row : Row p) :
    ∃ v : Point p, Covered p i v ∧
      (excluded row → ¬(edge row).holds v.atBit v.env) := by
  obtain ⟨r,j,l⟩ := row
  by_cases ex : excluded (p := p) (r,j,l)
  · by_cases h : p.le r i
    · have drop : excluded (p := p) (i,j,l) := by
        simp only [excluded,Bool.not_eq_true',← Bool.not_eq_true,Bool.or_eq_true] at ex ⊢
        exact fun u => ex (u.imp (hit_mono h) (hit_mono h))
      have no : ¬∀ m : Fin p.k, ¬p.le i m → hit (p := p) m j ∨ hit (p := p) m l :=
        fun yes => bad ⟨j,l,drop,yes⟩
      obtain ⟨m,fail⟩ := Classical.not_forall.mp no
      obtain ⟨miss,out⟩ := Classical.not_imp.mp fail
      have other : excluded (p := p) (m,j,l) := by simpa [excluded] using out
      exact ⟨double p r m,fun _ => ⟨m,miss,by rw [value]; simp [p.refl _ m.isLt]⟩,
        fun _ => misses r m j l ex other⟩
    · refine ⟨double p r r,?_,fun _ => misses r r j l ex ex⟩
      simp [Covered,value,h]
  · exact ⟨⟨p.empty,fun _ => false⟩,by simp [Covered,Order.empty],fun q => (ex q).elim⟩

end InvarGenT.Lattice.Pair

namespace InvarGenT.Lattice.Pair
variable {p : Order}

theorem obstruction {i : Fin p.k} (bad : ¬Covers p i) :
    ∃ a : Model p, a.Binary ∧ ¬a.Negative := by
  let f : Option (Row p) → Point p
    | none => ⟨p.empty,fun _ => false⟩
    | some r => (fill bad r).choose
  have every (x) : Covered p i (f x) := by
    cases x with
    | none => simp [f,Covered,Order.empty]
    | some r => exact (fill bad r).choose_spec.1
  let a := Point.product f
  refine ⟨a,(binary_iff a (Point.assignment f)).mpr ?_,?_⟩
  · intro r ex ok
    exact (fill bad r).choose_spec.2 ex ((Point.edge f _).mp ok (some r))
  · intro neg
    have le : a.d.le (a.g i) (a.d.sup a.g (Model.missing p i)) := by
      intro x hx
      obtain ⟨m,miss,yes⟩ := every x hx
      have mbr : m.val ∈ Model.missing p i := Model.mem_missing.mpr ⟨m.isLt,miss⟩
      exact a.d.below_sup a.g mbr x yes
    obtain ⟨j,m,yes⟩ := neg i i.isLt (Model.missing p i)
      (fun _ h => (Model.mem_missing.mp h).1) le
    exact (Model.mem_missing.mp m).2 yes

/-- Exact criterion for the two specifications to have the same models. -/
theorem boundary (p : Order) :
    (∀ a : Model p, a.Binary ↔ a.Negative) ↔ ∀ i, Covers p i := by
  constructor
  · intro all i
    apply Classical.byContradiction
    intro no
    obtain ⟨a,yes,bad⟩ := obstruction no
    exact bad ((all a).mp yes)
  · exact fun h a => ⟨sufficient h a,a.binary_of_negative⟩

def checkCover (p : Order) :=
  (indices p).all fun i =>
    (slots p).any fun j =>
      (slots p).any fun l =>
        excluded (p := p) (i,j,l) &&
        (indices p).all fun m => p.le i m || hit (p := p) m j || hit (p := p) m l

theorem checkCover_iff (p : Order) :
    checkCover p ↔ ∀ a : Model p, a.Binary ↔ a.Negative := by
  have mem (i : Fin p.k) : i ∈ indices p := List.mem_ofFn.mpr ⟨i,rfl⟩
  have slot (s : Slot p) : s ∈ slots p := by cases s <;> simp [slots,mem]
  simp only [boundary,Covers,checkCover,List.all_eq_true,List.any_eq_true,mem,slot,
    true_implies,true_and,Bool.and_eq_true,Bool.or_eq_true,or_assoc]
  exact forall_congr' fun _ => exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => forall_congr' fun _ =>
      ⟨fun h no => h.resolve_left no,fun h => Classical.or_iff_not_imp_left.mpr h⟩

end InvarGenT.Lattice.Pair

namespace InvarGenT.Lattice.Pair

def chain (n : Nat) : Order where
  k := n
  le x y := decide (x ≤ y)
  refl := by simp
  trans := by simp; intros; omega

theorem incomparable : checkCover (discrete 4) = false := by decide
theorem comparable : checkCover (chain 4) = true := by decide

end InvarGenT.Lattice.Pair
