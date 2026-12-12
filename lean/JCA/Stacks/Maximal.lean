import JCA.Stacks.Estimates

namespace JCA.Stacks.Maximal
variable {A : Type} (c : Codec A) (a : A)

def pushes : List (Edge Unit A) := [⟨(),(),false,.push a⟩]

def filled (h : Nat) : Config Unit A := ⟨(),List.replicate h a,[]⟩

theorem height_filled (h : Nat) : (filled a h).height = h := by simp [filled,Config.height]

theorem saturated (last : c.digit a + 1 = c.base) (h : Nat) :
    c.pack (List.replicate h a) + 1 = c.base^h := by
  induction h with
  | zero => simp [Codec.pack]
  | succ h ih =>
    rw [List.replicate_succ,Codec.pack,Nat.pow_succ',← ih,Nat.mul_succ]
    omega

theorem full_charge (last : c.digit a + 1 = c.base) (h j : Nat) :
    (Op.push a).cost c (c.pack (List.replicate h a)) j = ceiling c.base h := by
  have := c.nonzero a
  rw [Op.cost,ceiling,if_neg (by omega),← saturated c a last h,Nat.mul_succ]
  omega

theorem weighted (last : c.digit a + 1 = c.base) (h n : Nat) :
    Weighted c (pushes a) n (budget c.base h n) (filled a h) (filled a (h+n)) := by
  induction n with
  | zero => exact .refl _
  | succ n ih =>
    let e : Edge Unit A := ⟨(),(),false,.push a⟩
    have step := Weighted.next (e := e) (t := []) (xs := List.replicate (h+n) a)
      (ys := a::List.replicate (h+n) a) ih (List.mem_cons_self) rfl
    rw [budget,← full_charge c a last (h+n) (c.pack (a::List.replicate (h+n) a))]
    unfold filled
    rw [← Nat.add_assoc h n 1,List.replicate_succ]
    exact step

theorem rigid (last : c.digit a + 1 = c.base) {n k x y}
    (p : Weighted c (pushes a) n k x y) (h : Nat) (input : x = filled a h) :
    y = filled a (h+n) ∧ k = budget c.base h n := by
  induction p with
  | refl => exact ⟨input,rfl⟩
  | @next n k x e xs ys t _ m act ih =>
    have eq := ih input
    obtain rfl : e = ⟨(),(),false,.push a⟩ := List.mem_singleton.mp m
    obtain rfl : ys = a::xs := act
    simp only [atSide,filled,Config.mk.injEq,true_and] at eq
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := eq
    rw [budget,← full_charge c a last (h+n) (c.pack (a::List.replicate (h+n) a))]
    unfold filled
    rw [← Nat.add_assoc h n 1,List.replicate_succ]
    exact ⟨rfl,rfl⟩

/-- Every successful path to the target consumes the entire budget.
    The control graph consists of just one push self-loop. -/
theorem exact_worst (last : c.digit a + 1 = c.base) (h n k : Nat) :
    Path (Counter.Step (compile c (pushes a))) k (encode c (pushes a) (filled a h))
      (encode c (pushes a) (filled a (h+n))) ↔ k = budget c.base h n := by
  rw [exact_length]
  constructor
  · rintro ⟨m,p⟩
    obtain ⟨eq,time⟩ := rigid c a last p h rfl
    have := congrArg Config.height eq
    rw [height_filled,height_filled] at this
    rw [Nat.add_left_cancel this]
    exact time
  · rintro rfl
    exact ⟨n,weighted c a last h n⟩

end JCA.Stacks.Maximal
