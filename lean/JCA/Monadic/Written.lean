import JCA.Monadic.Reduction
import JCA.Monadic.Weight
import JCA.Colouring.Size

namespace JCA.Monadic
open Words Colouring

variable {S X H I : Type} {rank : S → Nat} (mono : Mono rank)

theorem written_length (p : Pattern rank X) :
    (flatten mono p).word.length + 1 = size p := by
  induction p with
  | hole => rfl
  | node f args ih =>
    rw [size,flatten]
    split
    · rename_i z
      have e (n : Nat) (h : n = 0) (g : Fin n → Nat) : (List.ofFn g).sum = 0 := by
        subst n; rfl
      rw [e _ z]
      rfl
    · rename_i pos
      have e (n : Nat) (h : n = 1) (g : Fin n → Nat) (i : Fin n) :
          (List.ofFn g).sum = g i := by
        subst n
        rw [show i = 0 by omega,List.ofFn_succ]
        simp
      rw [e _ (by have := mono f; omega) _ ⟨0,by omega⟩]
      exact congrArg Nat.succ (ih _)

variable (U : X → Prop) [DecidablePred U] (tips : X → Leaf (Const rank) H)

theorem length_side (p : Pattern rank X) :
    (side U tips mono p).word.length ≤ size p := by
  rw [← written_length mono]
  unfold side
  obtain ⟨w,z|i⟩ := flatten mono p
  · simp [encode,literal]
  · by_cases u : U i <;> simp [encode,literal,slot,u]

theorem mass_le (es : Constraint rank X) :
    mass (rows U tips mono es) ≤ written es := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    exact Nat.add_le_add (Nat.add_le_add (length_side mono U tips e.lhs)
      (length_side mono U tips e.rhs)) ih

variable {A Y : Type}
theorem rename_size (f : X → Y) (bs : Menu A X) {s} (m : s ∈ rename f bs) :
    ∃ t ∈ bs, s.length = t.length ∧ weight s = weight t := by
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp m
  exact ⟨t,mem,List.length_map _,by simp [weight,Unary.symbols,Function.comp_def]⟩

theorem weight_append (s t : System A X) :
    weight (s ++ t) = weight s + weight t := by
  simp [weight,Unary.symbols]

def count (is : List I) (D C : I → Constraint rank X) :=
  (is.map fun i => (D i).length + (C i).length).sum

def input (is : List I) (D C : I → Constraint rank X) :=
  (is.map fun i => written (D i) + written (C i)).sum

def budget (is : List I) (D C : I → Constraint rank X) :=
  input is D C + (count is D C)^2

variable [DecidableEq S] [DecidableEq H]
    (is : List I) (D C : I → Constraint rank X)

theorem compile_bound {s} (m : s ∈ compile U tips mono is D C) :
    s.length = count is D C ∧ weight s ≤ budget is D C := by
  induction is generalizing s with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact ⟨rfl,Nat.zero_le _⟩
  | cons i is ih =>
    obtain ⟨u,mu,r⟩ := List.mem_flatMap.mp m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp r
    obtain ⟨lv,bv⟩ := ih mv
    obtain ⟨t,mt,lu,bu⟩ := rename_size _ _ mu
    obtain ⟨lt',bt⟩ := emit_fits _ _ _ _ _ mt
    have bd := mass_le mono U tips (D i)
    have bc := mass_le mono U tips (C i)
    have sumSq (x y : Nat) : x^2 + y^2 ≤ (x+y)^2 := by
      simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add]
      omega
    have sum := sumSq ((D i).length + (C i).length) (count is D C)
    rw [List.length_append,weight_append]
    simp only [budget,input,count,List.map_cons,List.sum_cons,rows,List.length_map] at *
    omega

end JCA.Monadic

namespace JCA.Monadic
variable {S I : Type} {rank : S → Nat} {n : Nat} [DecidableEq S]
    (U : Fin n → Prop) [DecidablePred U] (mono : Mono rank)
    (symbols : List S) (is : List I) (D C : I → Constraint rank (Fin n))

theorem system_bound {s} (m : s ∈ systems U mono symbols is D C) :
    s.length = count is D C ∧ weight s ≤ budget is D C := by
  obtain ⟨tips,_,h⟩ := List.mem_flatMap.mp m
  exact compile_bound mono U tips is D C h

end JCA.Monadic
