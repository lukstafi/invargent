import JCA.Programs.Match
import InvarGenT.Generation

namespace JCA.Programs.Core
open InvarGenT

variable {S X : Type} {r : S → Nat} (P : Program r X) (symbols : Roster S)

noncomputable section

/-- Reserve tag numbers for the new datatypes. Arrow is recognized
    by the core arrow constructor, never a datatype with this number. -/
def code : Symbol S → Nat
  | .tag => 0
  | .field false => 1
  | .field true => 2
  | .result => 3
  | .arrow => 4
  | .original s => (symbols.key s).val + 5

theorem code_inj {s t : Symbol S} (eq : code symbols s = code symbols t) : s = t := by
  rcases s with x | _ | (_ | _) | _ | _ <;>
    rcases t with y | _ | (_ | _) | _ | _ <;>
      simp only [code] at * <;> first | rfl | omega | skip
  exact congrArg Symbol.original (symbols.key_inj (Fin.ext (Nat.add_right_cancel eq)))

def head : (s : Symbol S) → (Fin (P.rank s) → Ty) → Ty
  | .arrow, args => .arr (args ⟨0,by simp [Program.rank]⟩) (args ⟨1,by simp [Program.rank]⟩)
  | s, args => .data (code symbols s) (List.ofFn args) []

def tag : Ty → Nat
  | .data k _ _ => k
  | _ => 4

theorem tag_head (s : Symbol S) (args : Fin (P.rank s) → Ty) :
    tag (head P symbols s args) = code symbols s := by cases s <;> rfl

theorem ofFn_inj {n : Nat} {f g : Fin n → Ty} (h : List.ofFn f = List.ofFn g) : f = g := by
  induction n with
  | zero => funext i; exact nomatch i
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.cons.injEq] at h
    funext i
    cases i using Fin.cases with
    | zero => exact h.1
    | succ i => exact congrFun (ih h.2) i

theorem head_inj {s : Symbol S} {f g : Fin (P.rank s) → Ty}
    (h : head P symbols s f = head P symbols s g) : f = g := by
  cases s with
  | tag | result | field | original => exact ofFn_inj (Ty.data.inj h).2.1
  | arrow =>
    funext i
    have lt : i.val < 2 := i.isLt
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with z | o
    · have e : i = ⟨0,by simp [Program.rank]⟩ := Fin.ext z
      subst i; exact (Ty.arr.inj h).1
    · have e : i = ⟨1,by simp [Program.rank]⟩ := Fin.ext o
      subst i; exact (Ty.arr.inj h).2

def encode : P.Ty → Ty
  | .node s args => head P symbols s (fun i => encode (args i))

@[simp] theorem arrow (x y : P.Ty) :
    encode P symbols (P.arrow x y) = .arr (encode P symbols x) (encode P symbols y) := rfl

@[simp] theorem injective {s t : P.Ty} : encode P symbols s = encode P symbols t ↔ s = t := by
  refine ⟨?_,congrArg _⟩
  intro h
  induction s generalizing t with
  | node g args ih =>
    cases t with
    | node f ys =>
      rw [encode,encode] at h
      have eq := congrArg tag h
      rw [tag_head,tag_head] at eq
      have same := code_inj symbols eq
      subst f
      congr 1
      funext i
      exact ih i (congrFun (head_inj P symbols h) i)

end
end JCA.Programs.Core
