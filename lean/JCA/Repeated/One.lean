import JCA.Repeated.Boundary
import JCA.Repeated.ReadInput
import JCA.Repeated.Literal

namespace JCA.Repeated
open LinearExamples Branching Colouring Pattern

variable {S V : Type} {r : S → Nat} (P : Padding r)

/-- Bundle a conjunction by pairing its two columns separately. -/
def merge (d : Constraint r V) : Eqn r V :=
  ⟨(Size.kit P).pack (d.map Eqn.lhs),(Size.kit P).pack (d.map Eqn.rhs)⟩

theorem merge_iff (d : Constraint r V) (v : V → Tree r) :
    Holds [merge P d] v ↔ Holds d v := by
  have equal {s t : List (Tree r)} : (Size.kit P).seq s = (Size.kit P).seq t ↔ s = t :=
    ⟨(Size.kit P).seq_inj,fun e => by rw [e]⟩
  simp only [merge,Holds,List.forall_mem_singleton,Kit.eval_pack,equal]
  induction d with
  | nil => simp
  | cons e es ih => simp only [List.map_cons,List.cons.injEq,ih,List.forall_mem_cons]

def first (d : Constraint r V) := d.headD (merge P [])

theorem first_eq (d : Constraint r V) (len : d.length = 1) : [first P d] = d := by
  cases d with
  | nil => contradiction
  | cons x xs =>
    have eq : xs = [] := by simpa using len
    subst xs; rfl

theorem prefix_merge {n : Nat} {X : Type} (U : Fin n → Prop)
    (d c : Constraint r (Fin n)) (es : Samples r (Fin n) X) :
    Prefix U [merge P d] c es ↔ Prefix U d c es := by
  simp only [Prefix,Ordinary,Answers,merge_iff]

include P in
theorem Indexed.one {X : Type} (F : Indexed X r) (length : X → Nat) (accepts : X → Prop)
    (h : F.Correct accepts) (bound : Universal.WrittenLinear length F)
    (inj : ∀ x y, F.family.conclusion x = F.family.conclusion y → x = y) :
    ∃ p, ∃ d : Eqn r (Names 6 p), ∃ q : X → Eqn r (Names 6 p),
      ∃ z : Fin p → Tree r, ∃ b k : Nat,
        (∀ x y, q x = q y → x = y) ∧
        (∀ x, b + length x ≤ written [q x] ∧ written [q x] ≤ b + length x * k) ∧
        (blanks 6 z).count none = 2 ∧ (∀ i, (blanks 6 z).count (some i) = 1) ∧
        ∀ x, (Prefix (U 6 p) [d] [q x] [sample 6 z] ↔ accepts x) ∧
          Prefix (U 6 p) [d] [q x] [splitSample 6 z] := by
  let T := F.family
  obtain ⟨b,k,size⟩ := bound
  refine ⟨_,merge P T.premise,fun x => first P (T.conclusion x),T.inputs,b,k,
    ?_,?_,saved_count _ _,data_count _,?_⟩
  · intro x y eq
    apply inj
    rw [← first_eq P _ (h x).2.1.2.1,← first_eq P _ (h y).2.1.2.1]
    exact congrArg (fun e => [e]) eq
  · intro x
    rw [first_eq P _ (h x).2.1.2.1]
    exact size x
  · intro x
    rw [first_eq P _ (h x).2.1.2.1,prefix_merge,prefix_merge]
    exact ⟨(h x).1,(h x).2.2.1⟩

namespace Universal
open Stacks

include P in
/-- The single ordinary implication may use one equation on each side.
    The same example works for all CM2 input programs and starting
    configurations. Its repeated blank occurs in two distinct entries. -/
theorem one :
    ∃ p, ∃ d : Eqn r (Names 6 p), ∃ q : Instance → Eqn r (Names 6 p),
      ∃ z : Fin p → Tree r, ∃ b k : Nat,
        (∀ x y, q x = q y → x = y) ∧
        (∀ x, b + length x ≤ written [q x] ∧ written [q x] ≤ b + length x * k) ∧
        (blanks 6 z).count none = 2 ∧ (∀ i, (blanks 6 z).count (some i) = 1) ∧
        Lower (fun x => Prefix (Repeated.U 6 p) [d] [q x] [sample 6 z]) ∧
        ∀ x, (Prefix (Repeated.U 6 p) [d] [q x] [sample 6 z] ↔ accepts x) ∧
          Prefix (Repeated.U 6 p) [d] [q x] [splitSample 6 z] := by
  obtain ⟨p,d,q,z,b,k,i,size,count,singles,ok⟩ :=
    Indexed.one P _ _ _ (reduction P) (linear P) (fun x y eq =>
      input_inj x y (Indexed.recovers Interpreter.E.diagram
        (glyphs Interpreter.controls Interpreter.symbols)
        (letters Interpreter.controls Interpreter.symbols)
        (states Interpreter.controls Interpreter.symbols) P start eq))
  exact ⟨p,d,q,z,b,k,i,size,count,singles,diagonal (fun x => (ok x).1),ok⟩

end Universal
end JCA.Repeated
