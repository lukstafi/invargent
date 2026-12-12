import JCA.Repeated.Turing
import JCA.Repeated.Parameter

/- FSCD thm:veanes. One fixed system per Turing machine. A single
   variable receives an injective linear-size code of the input word. -/
namespace JCA.Repeated.TapeMachine
open JCA.Repeated.Stacks
open Binary History Rigid

variable {Q A : Type} [DecidableEq Q] [DecidableEq A]
    (M : Turing.Machine Q A) (qs : Cover Q) (as : Cover A)

abbrev Constant (Q A : Type) := Sym (Glyph (Option Q) A) (Letter (Option Q) A) (State (Option Q) A)

def system := parameter (engine M).diagram (moves qs as) (views qs as) (checks qs as) .last .last
def code (w : List A) : Chains.Data (Constant Q A) := data Sym.seen (start M w)

omit [DecidableEq Q] [DecidableEq A] in
theorem code_inj {v w : List A} (eq : code M v = code M w) : v = w := by
  have h := visible_inj (data_inj (fun _ _ e => Sym.seen.inj e) eq)
  exact congrArg (fun z => z.v.r) h

omit [DecidableEq Q] [DecidableEq A] in
theorem code_size (w : List A) : size (code M w) = 11 + 2 * w.length := by
  have cost (l : List A) :
      size (data (C := Constant Q A) Sym.seen (pack l (.atom .last))) = 1 + 2 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change 1 + size (data (C := Constant Q A) Sym.seen (pack l (.atom .last))) + 1 = _
      rw [ih,List.length_cons]
      omega
  simp only [code,start,visible,live,Turing.Window.initial,data,size,tape,cost,List.length_reverse,
    List.length_nil]
  omega

theorem pinned (w : List A) :
    (∃ d, (system M qs as).Solves d ∧ d none = code M w) ↔ M.Halts w :=
  (parameter_iff _ _ _ _ _ _ _).trans (shift M w)

include qs as in
theorem veanes :
    ∃ C : Type, ∃ F : Chains.System Rigid.Index C (Option Bool), ∃ f : List A → Chains.Data C,
      (∀ v w, f v = f w → v = w) ∧
      (∀ w, size (f w) = 11 + 2 * w.length) ∧
      ∀ w, (∃ d, F.Solves d ∧ d none = f w) ↔ M.Halts w :=
  ⟨_,system M qs as,code M,fun _ _ => code_inj M,code_size M,pinned M qs as⟩

end JCA.Repeated.TapeMachine
