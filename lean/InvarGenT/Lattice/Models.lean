import InvarGenT.Lattice.Separate
import InvarGenT.Lattice.Bits

namespace InvarGenT.Lattice

def power (k : Nat) : DL where
  V := BitVec (k+1)
  le := subset
  bot := 0
  top := BitVec.allOnes _
  meet := (· &&& ·)
  join := (· ||| ·)
  refl x := by simp [subset]
  trans h g := subset_iff.mpr fun i m u => subset_iff.mp g i m (subset_iff.mp h i m u)
  antisymm := subset_antisymm _ _
  least x := by simp [subset]
  greatest x := subset_iff.mpr fun i h _ => by simp [h]
  strict h := by
    have u := subset_iff.mp h 0 (Nat.zero_lt_succ k) (by simp)
    simp at u
  lower x y z := by simp only [subset_iff,BitVec.getMsbD_and,Bool.and_eq_true,forall_and]
  upper x y z := by
    simp only [subset_iff,BitVec.getMsbD_or,Bool.or_eq_true,or_imp,forall_and]
  distrib x y z := by
    apply BitVec.eq_of_getMsbD_eq
    intro i _
    simp only [BitVec.getMsbD_and,BitVec.getMsbD_or]
    cases x.getMsbD i <;> simp

def DL.sup (d : DL) (g : Nat → d.V) : List Nat → d.V
  | [] => d.bot
  | j :: js => d.join (g j) (sup d g js)

structure Model (p : Order) where
  d : DL
  g : Nat → d.V
  order : ∀ i < p.k, ∀ j < p.k, p.le i j → d.le (g i) (g j)

namespace Model
variable {p : Order} (a : Model p)

/-- A generator below a finite join of generators lies below one
    summand. The empty join rules out a bottom generator. -/
def Negative :=
  ∀ i < p.k, ∀ js : List Nat, (∀ j ∈ js, j < p.k) →
    a.d.le (a.g i) (a.d.sup a.g js) → ∃ j ∈ js, p.le i j

def Binary :=
  (∀ i : Fin p.k, ¬a.d.le (a.g i) a.d.bot) ∧
  (∀ i j : Fin p.k, a.d.le (a.g i) (a.g j) → p.le i j) ∧
  (∀ i j l : Fin p.k, a.d.le (a.g i) (a.d.join (a.g j) (a.g l)) → p.le i j ∨ p.le i l)

theorem binary_of_negative (h : a.Negative) : a.Binary := by
  have unit (x : a.d.V) : a.d.join x a.d.bot = x :=
    a.d.antisymm ((a.d.upper ..).mpr ⟨a.d.refl _,a.d.least _⟩) (a.d.joinL ..)
  refine ⟨fun i => ?_,fun i j => ?_,fun i j l => ?_⟩
  · simpa [DL.sup] using h i i.isLt [] (by simp)
  · simpa [DL.sup,unit] using h i i.isLt [j] (by simp)
  · simpa [DL.sup,unit] using h i i.isLt [j,l] (by simp)

end Model

namespace Order
variable (p : Order)

def powerset (w : p.World) : Model p where
  d := power p.k
  g := p.constant w
  order i hi j hj := (p.faithful w i j hi hj).mpr

theorem sup_bit (w : p.World) {i : Nat} (hi : i < p.k) (js : List Nat) :
    (show BitVec (p.k+1) from (power p.k).sup (p.constant w) js).getMsbD (i+1) ↔
      ∃ j ∈ js, p.le i j := by
  induction js with
  | nil => simp [DL.sup,power]
  | cons j js ih =>
    change (p.constant w j ||| _).getMsbD _ = true ↔ _
    rw [BitVec.getMsbD_or,Bool.or_eq_true,p.fixed_bit _ _ _ hi,ih]
    simp

theorem negative (w : p.World) : (p.powerset w).Negative := by
  intro i hi js _ incl
  apply (p.sup_bit w hi _).mp
  exact subset_iff.mp incl (i+1) (Nat.succ_lt_succ hi) (by
    change (p.constant w i).getMsbD (i+1)
    rw [p.fixed_bit _ _ _ hi]; exact p.refl i hi)

end Order
end InvarGenT.Lattice
