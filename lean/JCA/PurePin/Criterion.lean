import JCA.PurePin.Translate

namespace JCA.PurePin
open Pattern Partition LinearExamples
open GroundPin renaming Alphabet → Kit
variable {S H : Type} {rank : S → Nat}

variable {X : Type} {D C : Edges X} {h s : X → Nat}
    (A : Kit rank)

theorem tower_add (i j : Nat) (v : Tree rank) :
    A.tower (i+j) v = A.tower i (A.tower j v) := by
  induction i with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,GroundPin.Alphabet.tower,ih]; rfl

def pad (v : X → Tree rank) (s : X → Nat) (x : X) := A.tower (s x) (v x)

theorem pad_iff {E : Edges X} (shift : Equal E s) (v : X → Tree rank) :
    Equal E (pad A v s) ↔ Equal E v := by
  constructor
  · intro e a m
    have eq := e a m
    rw [pad,pad,shift a m] at eq
    exact A.tower_inj _ eq
  · intro e a m
    rw [pad,pad,shift a m,e a m]

theorem relevance (d : Equal D s) (c : Equal C s) (force : Forces D C (label h s))
    (v) (mem : inst (plan A h s) v) (pre : Holds (terms rank D) v) :
    Holds (terms rank C) v := by
  obtain ⟨ρ,hv⟩ := mem
  let w (k : Nat) := A.tower k (ρ k)
  have eq : pad A v s = w ∘ label h s := by
    funext x
    rw [pad,hv,plan,A.eval_build,eval,Function.comp_apply]
    unfold w label
    rw [Nat.add_comm (h x),tower_add]
  rw [holds,← pad_iff A d,eq] at pre
  rw [holds,← pad_iff A c,eq]
  exact force.extend w pre

/-- Each connected component of D ∪ C chooses a single translation
    of its example heights. After translation D has to connect the ends
    of every C edge. This criterion does not depend on the signature. -/
theorem criterion {xs : List X} (all : ∀ x, x ∈ xs) :
    Problem A D C h ↔ Placement D C h := by
  refine ⟨translate all,?_⟩
  rintro ⟨s,d,c,force⟩
  exact write A D C h all ⟨fun _ =>
    ⟨low A all h d,relevance A d c force⟩,high A h s⟩

theorem transfer {T : Type} {r : T → Nat} (B : Kit r) {xs : List X} (all : ∀ x, x ∈ xs) :
    Problem A D C h ↔ Problem B D C h :=
  (criterion A all).trans (criterion B all).symm

end JCA.PurePin
