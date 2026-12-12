import JCA.BinaryCode.Branching

namespace JCA.BinaryCode.Branching
open RationalWire RationalReplay

variable {S I C X Q Y : Type} {r : S → Nat} (L : Branching r)

def equation (e : Eqn bit X) : Eqn r X := ⟨L.term e.lhs,L.term e.rhs⟩

def widen (P : Plain bit X) : Plain r X where
  D b := L.equation (P.D b)
  C b := L.equation (P.C b)

theorem term_atom : L.term (minimal.atom : Term X) = L.atom := rfl

theorem term_pair (s t : Term X) :
    L.term (minimal.pair s t) = L.pair (L.term s) (L.term t) := rfl

theorem sub_atom (σ : X → Pattern r Y) : (L.atom).sub σ = L.atom := by
  rw [atom,Pattern.sub,atom]
  apply congrArg
  funext i
  exact Fin.elim0 (Fin.cast L.nullary i)

theorem sub_pair (s t : Pattern r X) (σ : X → Pattern r Y) :
    (L.pair s t).sub σ = L.pair (s.sub σ) (t.sub σ) := by
  rw [pair,Pattern.sub,pair]
  apply congrArg
  funext i
  unfold pad
  split
  · rfl
  · split
    · rfl
    · exact L.sub_atom _

theorem term_sub (p : Term X) (σ : X → Term Y) :
    L.term (p.sub σ) = (L.term p).sub (L.term ∘ σ) := by
  induction p with
  | hole => rfl
  | node g xs ih =>
    cases g
    · exact (L.sub_atom _).symm
    · change L.pair (L.term ((xs _).sub σ)) (L.term ((xs _).sub σ)) =
        (L.pair (L.term (xs _)) (L.term (xs _))).sub _
      rw [sub_pair,ih,ih]

theorem map_pre (qs : List Q) (p : Q → Pin bit X) :
    L.map (premise qs p) = premise qs (L.pin ∘ p) := by
  simp only [map,premise,equations,List.map_map,Function.comp_def,term_sub]
  rfl

theorem pack_map (es : Constraint bit X) : L.pack (L.map es) = L.equation (minimal.pack es) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show L.map (e :: es) = L.equation e :: L.map es from rfl,pack,ih,Alphabet.pack]
    rfl

theorem widen_plain (qs : List Q) (l u : Q → Pin bit X) (A B : Constraint bit (Q ⊕ X)) :
    L.plain qs l u A B = L.widen (minimal.plain qs l u A B) := by
  unfold plain widen Alphabet.plain
  congr 1
  · funext b; cases b <;> simp only [Bool.false_eq_true,if_false,if_true,← map_pre,pack_map]
  · funext b; cases b <;> simp only [Bool.false_eq_true,if_false,if_true,pack_map]

def Selected : Pattern r X → Prop
  | .hole _ => True
  | .node g xs => (g = L.a ∨ g = L.f) ∧ ∀ i, Selected (xs i)

theorem selected_atom : L.Selected (L.atom : Pattern r X) :=
  ⟨.inl rfl,fun i => Fin.elim0 (Fin.cast L.nullary i)⟩

theorem selected_pair {u v : Pattern r X} (a : L.Selected u) (b : L.Selected v) :
    L.Selected (L.pair u v) := by
  refine ⟨.inr rfl,?_⟩
  intro i
  unfold pad
  split
  · exact a
  · split
    · exact b
    · exact L.selected_atom

theorem selected (t : Term X) : L.Selected (L.term t) := by
  induction t with
  | hole => trivial
  | node g args ih =>
    cases g
    · exact L.selected_atom
    · exact L.selected_pair (ih _) (ih _)

variable [DecidableEq I] [DecidableEq C] [DecidableEq X] (M : Chains.System I C X)

/-- Widening introduces no new variables or equations. -/
theorem widen_source : L.source M = L.widen (smallest M) := L.widen_plain _ _ _ _ _

theorem source_symbols (b : Bool) :
    L.Selected ((L.source M).D b).lhs ∧ L.Selected ((L.source M).D b).rhs ∧
    L.Selected ((L.source M).C b).lhs ∧ L.Selected ((L.source M).C b).rhs := by
  rw [widen_source]
  exact ⟨L.selected _,L.selected _,L.selected _,L.selected _⟩

end JCA.BinaryCode.Branching
