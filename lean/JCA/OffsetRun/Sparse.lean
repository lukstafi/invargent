import JCA.OffsetRun.Greedy

namespace JCA.OffsetRun.Average
variable {n r k l d : Nat}

abbrev Rows (n : Nat) := Fin n → List Nat

/-- At the test origin zero, a cover forces the matching translated
    row to lie at zero. The input lists can repeat values. -/
def Rigid (rows : Rows n) :=
  ∀ i (Z Y : Fin n → Int), (∀ a ∈ rows i, (∃ x, (a : Int) = Z x) ∨
    ∃ x, ∃ b ∈ rows x, (a : Int) = Y x + b) → Y i = 0

def short (r : Nat) (row : List Nat) := (List.range r).filter (· ∈ row)
def long (r : Nat) (row : List Nat) := row.filter (r ≤ ·)

theorem short_iff {a : Nat} {row : List Nat} : a ∈ short r row ↔ a < r ∧ a ∈ row := by
  simp [short]

theorem short_distinct (r : Nat) (row : List Nat) : (short r row).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem place (xs : List Nat) (le : xs.length ≤ n) :
    ∃ Z : Fin n → Int, ∀ a ∈ xs, ∃ x, (a : Int) = Z x := by
  refine ⟨fun i => ((xs[i.val]?).getD 0 : Nat),fun a m => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  refine ⟨Fin.castLE le i,?_⟩
  simp [List.getElem?_eq_getElem i.isLt]

theorem left_bound (posR : 0 < r) {M t j : Nat} (enough : 2*r < (d+1)*l) (length : l ≤ j)
    (ineq : t*M*j + 2*r*t ≤ 2*r*M) : t ≤ d := by
  by_cases pos : 0 < M
  · have h : t*j ≤ 2*r := by
      apply Nat.le_of_mul_le_mul_right _ pos
      rw [Nat.mul_right_comm]
      omega
    apply Nat.le_of_not_lt
    intro gt
    have step : (d+1)*l ≤ t*j := Nat.mul_le_mul gt length
    omega
  · have eq : M = 0 := by omega
    rw [eq,Nat.mul_zero,Nat.zero_mul,Nat.zero_add] at ineq
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*r by omega)
    omega

/-- A target with at most k large labels cannot face l distinct other
    rows whose short supports are all at least as large as its own. -/
theorem sparse (pos : 0 < r) (enough : 2*r < (d+1)*l) (room : k+d ≤ n)
    (rows : Rows n) (rigid : Rigid rows) (i : Fin n)
    (few : (long r (rows i)).length ≤ k) (xs : List (Fin n)) (nd : xs.Nodup)
    (ne : i ∉ xs) (length : l ≤ xs.length)
    (least : ∀ x ∈ xs, (short r (rows i)).length ≤ (short r (rows x)).length) : False := by
  let B := fun x => short r (rows x)
  have small (x : Fin n) (a) (h : a ∈ B x) := (short_iff.mp h).1
  have good (x) (m : x ∈ xs) := And.intro (small x) (And.intro (short_distinct r (rows x)) (least x m))
  obtain ⟨Y,cs,_,miss,all,h⟩ := many pos B xs nd good (B i) (small i)
  have le := left_bound pos enough length h
  obtain ⟨Z,cover⟩ := place (long r (rows i) ++ cs) (n := n) (by rw [List.length_append]; omega)
  have eq : Y i = 0 := by
    refine rigid i Z Y ?_
    intro a m
    rcases Nat.lt_or_ge a r with lt|ge
    · rcases all a (short_iff.mpr ⟨lt,m⟩) with mem|⟨x,_,b,hit,e⟩
      · exact .inl (cover a (List.mem_append.mpr (.inr mem)))
      · exact .inr ⟨x,b,(short_iff.mp hit).2,e⟩
    · exact .inl (cover a (List.mem_append.mpr (.inl (by simp [long,m,ge]))))
  rw [miss i ne] at eq
  contradiction

end JCA.OffsetRun.Average
