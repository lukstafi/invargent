import JCA.Monadic.Solve
import JCA.Words.Controls
import JCA.Constants.Base

namespace JCA.Monadic.Controls
open Words.Controls

def a : Pattern rank (Fin 2) := .node false Fin.elim0
def g (t : Pattern rank (Fin 2)) : Pattern rank (Fin 2) := .node true (fun _ => t)

def sample (b : Bool) := if b then g a else a

def D (b : Bool) : Constraint rank (Fin 2) := [⟨.hole 0,sample b⟩]

def C (b : Bool) : Constraint rank (Fin 2) := [⟨.hole 1,g (sample b)⟩]

def bad (b : Bool) : Constraint rank (Fin 2) := [⟨.hole 1,if b then a else g a⟩]

def prefixU (i : Fin 2) := i.val = 0
instance : DecidablePred prefixU := fun i => inferInstanceAs (Decidable (i.val = 0))

instance : Subsingleton (Words.Letter rank) := by
  have only (x : Words.Letter rank) : x.val = true := by
    obtain ⟨b,h⟩ := x
    cases b <;> first | rfl | contradiction
  exact ⟨fun x y => Subtype.ext ((only x).trans (only y).symm)⟩

def alphabet : Alphabet rank := ⟨.node false Fin.elim0,false,true,Bool.false_ne_true⟩

theorem listedAll : ∀ b : Bool, b ∈ [false,true] := by decide

def solve (out : Bool → Constraint rank (Fin 2)) :=
  oneLetter prefixU mono [false,true] [false,true] D out

theorem separate : ¬∃ v, ∀ b, Holds (D b) v := by
  rintro ⟨v,h⟩
  have x := h false _ (.head _)
  have y := h true _ (.head _)
  exact Bool.false_ne_true (Tree.node.inj (x.symm.trans y)).1

end JCA.Monadic.Controls

namespace JCA.Monadic.Controls
open Words.Controls

def expected : Constraint rank (Fin 2 ⊕ Fin 2) :=
  [⟨.hole (.inl 0), .hole (.inl 0)⟩,
   ⟨.hole (.inl 1), .node true fun _ => .hole (.inl 0)⟩]

theorem inferred : solve C = some expected := by rfl

theorem accepted : JCA.Valid prefixU expected ∧ Answers D C (projects expected) :=
  oneLetter_sound prefixU mono [false,true] [false,true] D C alphabet listedAll listedAll inferred

theorem rejected : ¬HasPrefixAnswer prefixU D bad := by
  rw [← oneLetter_iff prefixU mono _ _ D bad alphabet listedAll listedAll]
  decide

end JCA.Monadic.Controls
