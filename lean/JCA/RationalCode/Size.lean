import JCA.RationalCode.Compiler
import JCA.RationalWire.Pack

namespace JCA.RationalCode
open RationalTrees RationalReplay
variable {S X Y V W : Type} {a : S → Nat}

/-- Count written occurrences, including holes and repeated subterms. -/
def nodes (t : Pattern a Y) := (Rational.Closure.terms t).length

def written (C : Constraint a Y) := (Rational.Closure.written C []).length

private theorem ofFn_map {n : Nat} (f : Fin n → V) (g : V → W) :
    (List.ofFn f).map g = List.ofFn (fun i => g (f i)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.ofFn_succ,List.map_cons,List.ofFn_succ,ih]

theorem nodes_node (f : S) (cs : Fin (a f) → Pattern a Y) :
    nodes (.node f cs) = (List.ofFn fun j => nodes (cs j)).sum + 1 := by
  unfold nodes
  rw [Rational.Closure.terms,List.length_cons,List.length_flatten,ofFn_map]

theorem written_cons (e : Eqn a Y) (C : Constraint a Y) :
    written (e :: C) = nodes e.lhs + nodes e.rhs + written C := by
  simp [written,nodes,Rational.Closure.written,Nat.add_assoc]

theorem nodes_sub (t : Pattern a Y) (f : Y → V) :
    nodes (t.sub (Pattern.hole ∘ f)) = nodes t := by
  induction t with
  | hole => rfl
  | node g args ih => simp only [Pattern.sub,nodes_node,ih]

theorem numeral_size (n : Nat) : nodes (digits n : Pattern rank Y) = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits,nodes_node]
    simp [rank,List.ofFn_succ,ih]

theorem scale_sum {n k : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i * k) :
    (List.ofFn f).sum ≤ (List.ofFn g).sum * k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.sum_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (h 0) (ih (fun i => h i.succ))

variable [DecidableEq X] (xs : Binary.Cover X)

def scale := 6 + xs.items.length * 384

theorem term_bound (t : Pattern (arity (X := X)) Y) :
    nodes (term xs t) ≤ nodes t * scale xs := by
  have large : 1 ≤ scale xs := by unfold scale; omega
  induction t with
  | hole =>
    change 1 ≤ 1 * _
    simpa using large
  | node f args ih =>
    rw [term,nodes_node,nodes_node,Nat.add_mul,Nat.one_mul]
    have bound := scale_sum ih
    have extra := number_lt xs f
    cases f with
    | payload m b i | clock m b i | tag m b i =>
      simp only [children,rank,arity,head,List.ofFn_succ,List.ofFn_zero,List.sum_cons,
        List.sum_nil,numeral_size,scale]
      omega
    | _ => exact Nat.add_le_add bound large

theorem written_bound (C : Constraint (arity (X := X)) Y) :
    written (equations xs C) ≤ written C * scale xs := by
  unfold equations
  induction C with
  | nil => exact Nat.zero_le _
  | cons e C ih =>
    rw [List.map_cons,written_cons,written_cons,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (Nat.add_le_add (term_bound xs _) (term_bound xs _)) ih

theorem premise_bound {Q : Type} (qs : List Q) (p : Q → Pins.Form X Y) :
    written (premise qs (pin xs ∘ p)) ≤ written (premise qs p) * scale xs := by
  unfold premise JCA.equations
  induction qs with
  | nil => exact Nat.zero_le _
  | cons q qs ih =>
    rw [List.map_cons,List.map_cons,written_cons,written_cons,Nat.add_mul,Nat.add_mul]
    apply Nat.add_le_add _ ih
    apply Nat.add_le_add
    · change 1 ≤ 1 * scale xs
      unfold scale
      omega
    · simp only [nodes_sub]
      exact term_bound xs (p q).term

theorem pack_nodes (A : RationalWire.Alphabet a) (C : Constraint a Y) :
    nodes (A.pack C).lhs + nodes (A.pack C).rhs = written C + 2 * C.length + 2 := by
  have pair_size (t u : Pattern a Y) : nodes (A.pair t u) = nodes t + nodes u + 1 := by
    have sum (k : Nat) (h : k = 2) :
        (List.ofFn fun i : Fin k => nodes (if i.val = 0 then t else u)).sum =
          nodes t + nodes u := by
      subst k
      simp [List.ofFn_succ]
    exact (nodes_node _ _).trans (congrArg (·+1) (sum _ A.binary))
  induction C with
  | nil =>
    have h : nodes (A.atom : Pattern a Y) = 1 := by
      rw [RationalWire.Alphabet.atom,nodes_node]
      have nil (f : Fin (a A.a) → Nat) : List.ofFn f = [] :=
        List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,A.nullary])
      rw [nil]
      rfl
    rw [RationalWire.Alphabet.pack]
    simp only [h]
    rfl
  | cons e C ih =>
    rw [RationalWire.Alphabet.pack,written_cons,List.length_cons]
    simp only [pair_size]
    omega

end JCA.RationalCode
