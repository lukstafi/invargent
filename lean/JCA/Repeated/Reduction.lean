import JCA.Repeated.Binary
import JCA.Repeated.Prefix
import JCA.Repeated.Counts

/- Rounds 17 and 35. The data-variable count and rule table determine
   the prefix. That same table determines the entire required example. -/
namespace JCA.Repeated.Rules
open Binary Branching LinearExamples Certificate

variable {G S : Type} {L : Layout (G ⊕ Unit)} {k h : Nat} {r : S → Nat}
  (R : Rules L k) (P : Padding r)

/-- The only input-dependent part. -/
def row (s t : Source L (Fin h)) := (R.request s t).map P.pad

def arguments (j : Port k) := P.pad.tree (Signature.ground (R.rcall j))

def fixed (h : Nat) := sample h (R.arguments P)

theorem reduction (s t : Source L (Fin h)) :
    Prefix (U h (k+k+1)) (R.row P s t).premise (R.row P s t).conclusion [R.fixed P h] ↔
      R.Possible s t :=
  (Request.prefix_iff P.alphabet (R.row P s t)).trans
    ((Request.pad_iff P _).trans ((R.request_iff s t).trans (R.encoded_iff s t)))

theorem shape (s t : Source L (Fin h)) :
    (R.row P s t).premise.length = k+k+1 ∧ (R.row P s t).conclusion.length = 1 ∧
    let vars := (names (h+(k+k+1)+2)).flatMap (fun x => (R.fixed P h x).vars)
    vars.count none = 2 ∧ (∀ i, vars.count (some i) = 1) ∧
    ¬ Restricted.Linear (names (h+(k+k+1)+2)) (R.fixed P h) :=
  ⟨(R.row P s t).lengths.1,(R.row P s t).lengths.2,
   saved_count _ _,data_count _,nonlinear _ _⟩

/-- Apply a fixed ground rewrite problem to a family of input words.
    The caller supplies the source language theorem. Each rewrite in
    the hypothesis changes a single address in the forward direction. -/
theorem fixed_reduction {Word : Type} (s t : Word → Source L (Fin h))
    (accepts : Word → Prop)
    (source : ∀ w, accepts w ↔ ∃ d, R.Steps (fill d (s w)) (fill d (t w))) (w : Word) :
    Prefix (U h (k+k+1))
      (R.row P (s w) (t w)).premise (R.row P (s w) (t w)).conclusion
      [R.fixed P h] ↔ accepts w := by
  rw [R.reduction,source,Possible]
  exact exists_congr fun _ => reach_iff

end JCA.Repeated.Rules

namespace JCA.Repeated
open Binary

variable {G : Type} [DecidableEq G] (letters : Cover G) (arity : G → Nat) {k : Nat}

def tags (k : Nat) := layout letters ⟨[()],fun _ => by simp⟩ arity k

/-- No tag assignment or fresh constructors are required as part of
    the input signature. One closed term supplies a fallback value. -/
def table (left right : Fin k → Pattern arity Empty) (base : Pattern arity Empty) :
    Rules (tags letters arity k) k where
  left := left
  right := right
  room := Nat.lt_succ_self _
  binary _ := rfl
  base := base

end JCA.Repeated
