import JCA.LocalSlots.Multiplicity

namespace JCA.LocalSlots.Colours
open Programs

variable {b p d : Nat}

def tail (p : Nat) (i : Fin (b^(p+1))) : Fin (b^p) :=
  ⟨i.val / b,Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm,← Nat.pow_succ]; exact i.isLt)⟩

def digit (h : 0 < b) : ∀ p, Fin (b^p) → Fin p → Fin b
  | 0, _, i => Fin.elim0 i
  | p+1, v, j => Fin.cases ⟨v.val % b,Nat.mod_lt _ h⟩
      (digit h p (tail p v)) j

theorem digit_inj (h : 0 < b) (u v : Fin (b^p))
    (he : ∀ i, digit h p u i = digit h p v i) : u = v := by
  induction p with
  | zero =>
    have l := u.isLt
    have r := v.isLt
    simp only [Nat.pow_zero] at l r
    exact Fin.ext (by omega)
  | succ p ih =>
    have same : tail p u = tail p v := ih _ _ (fun i => by
      simpa only [digit,Fin.cases_succ] using he i.succ)
    have low : u.val % b = v.val % b := congrArg Fin.val (he 0)
    have high : u.val / b = v.val / b := congrArg Fin.val same
    apply Fin.ext
    apply (Nat.div_add_mod _ b).symm.trans
    rw [high,low,Nat.div_add_mod]

/-- One p-ary operation and b constants. -/
def rank (b p : Nat) : Option (Fin b) → Nat
  | none => p
  | some _ => 0

def alphabet (b : Nat) : Roster (Option (Fin b)) where
  items := none :: List.ofFn some
  complete := by rintro (_|j) <;> simp
  unique := List.nodup_cons.mpr ⟨by simp,Constants.nodup_ofFn fun _ _ e => Option.some.inj e⟩

def split (h : 0 < b) (p d : Nat) (v : Fin (b^(p^(d+1)))) : Fin p → Fin (b^(p^d)) :=
  digit (Nat.pow_pos h) p (Fin.cast (by rw [Nat.pow_succ p, Nat.pow_mul]) v)

/-- All colourings of the leaves of a full p-ary tree. -/
def tree (h : 0 < b) (p : Nat) : ∀ d, Fin (b^(p^d)) → Tree (rank b p)
  | 0, v => .node (some (Fin.cast (by simp) v)) Fin.elim0
  | d+1, v => .node none (fun j => tree h p d (split h p d v j))

theorem injective (h : 0 < b) (u v : Fin (b^(p^d))) (eq : tree h p d u = tree h p d v) :
    u = v := by
  induction d with
  | zero =>
    rw [tree,tree] at eq
    have e := congrArg Fin.val (Option.some.inj (Tree.node.inj eq).1)
    exact Fin.ext e
  | succ d ih =>
    rw [tree,tree] at eq
    have es := eq_of_heq (Tree.node.inj eq).2
    have all (j) : split h p d u j = split h p d v j := ih _ _ (congrFun es j)
    have e := congrArg Fin.val (digit_inj (Nat.pow_pos h) _ _ all)
    exact Fin.ext e

theorem depth (h : 0 < b) (v : Fin (b^(p^d))) : (tree h p d v).depth ≤ d + 1 := by
  induction d with
  | zero => rw [tree]; exact Nat.le_refl _
  | succ d ih =>
    rw [tree,Tree.depth,Nat.succ_le_succ_iff]
    apply max_le
    intro _ m
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp m
    exact ih _

def pins (h : 0 < b) (p d : Nat) : Pins (rank b p) (b^(p^(d+1))) where
  pin := some ⟨0,h⟩
  zero := rfl
  target := tree h p (d+1)
  clash := by intro j f e; rw [tree] at e; cases (Tree.node.inj e).1

theorem distinct (h : 0 < b) (p d : Nat) : (pins h p d).Distinct := injective h

/-- At height d+2 any multiplicity cutoff must be at least
    b^(p^(d+1)), already doubly exponential for b = p = 2. -/
theorem threshold_lower (h : 0 < b) (p d k : Nat) (t : Threshold (rank b p) (d+2) k) :
    b^(p^(d+1)) ≤ k :=
  (pins h p d).lower (distinct h p d) (alphabet b) (Nat.zero_lt_succ _) (fun j => depth h j) t

theorem dictionary_lower (h : 0 < b) (p d : Nat) {words}
    (t : Dictionary (rank b p) (d+2) words) :
    b^(p^(d+1)) ≤ words.length :=
  (pins h p d).dictionary_size (distinct h p d) (Nat.zero_lt_succ _) (fun j => depth h j) t

end JCA.LocalSlots.Colours
