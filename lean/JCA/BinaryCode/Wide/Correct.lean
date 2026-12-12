import JCA.BinaryCode.Wide.Decode

namespace JCA.BinaryCode.Branching
open RationalReplay RationalWire

variable {S X Q V : Type} {r : S → Nat} (L : Branching r)

def atom : Pattern r V := .node L.a L.constArgs
def pair (x y : Pattern r V) : Pattern r V := .node L.f (L.pad L.atom x y)

def pack : Constraint r V → Eqn r V
  | [] => ⟨L.atom,L.atom⟩
  | e :: es => ⟨L.pair e.lhs (pack es).lhs,L.pair e.rhs (pack es).rhs⟩

theorem pair_eq (v : V → Rational.Tree r) (p q s t : Pattern r V) :
    Rational.eval v (L.pair p q) = Rational.eval v (L.pair s t) ↔
      Rational.eval v p = Rational.eval v s ∧ Rational.eval v q = Rational.eval v t := by
  simp only [pair,pad,Rational.eval]
  constructor
  · intro eq
    have h := eq_of_heq (Rational.Tree.node.inj eq).2
    exact ⟨congrFun h ⟨0,Nat.lt_of_lt_of_le (by decide) L.wide⟩,congrFun h ⟨1,L.wide⟩⟩
  · intro h
    apply congrArg
    funext i
    split
    · exact h.1
    · split
      · exact h.2
      · rfl

theorem packed (es : Constraint r V) (v : V → Rational.Tree r) :
    Rational.Holds [L.pack es] v ↔ Rational.Holds es v := by
  induction es with
  | nil => simp [Rational.Holds,pack]
  | cons e es ih =>
    simp only [Rational.Holds,List.forall_mem_singleton] at ih
    simp only [Rational.Holds,List.forall_mem_singleton,List.forall_mem_cons,pack,L.pair_eq,ih]

variable {l u : Q → Pin bit X} {C D : Constraint bit (Q ⊕ X)}

theorem heads (h : ∀ q, (l q).head ≠ (u q).head) (q : Q) :
    ((L.pin ∘ l) q).head ≠ ((L.pin ∘ u) q).head := by
  have each (p s : Pin bit X) (ne : p.head ≠ s.head) : (L.pin p).head ≠ (L.pin s).head := by
    obtain ⟨a,_⟩ := p
    obtain ⟨b,_⟩ := s
    cases a <;> cases b <;>
      first | exact L.different | exact Ne.symm L.different | exact (ne rfl).elim
  exact each _ _ (h q)

theorem separate (sep : ∀ v w i j, ports l v i = ports l v j → ports u w i = ports u w j → i = j)
    (v w : X → Rational.Tree r) (i j : Q)
    (left : ports (L.pin ∘ l) v i = ports (L.pin ∘ l) v j)
    (right : ports (L.pin ∘ u) w i = ports (L.pin ∘ u) w j) : i = j := by
  apply sep (L.decode ∘ v) (L.decode ∘ w)
  · rw [← L.decode_port,← L.decode_port,left]
  · rw [← L.decode_port,← L.decode_port,right]

def plain (qs : List Q) (l u : Q → Pin bit X) (C D : Constraint bit (Q ⊕ X)) :
    Plain r (Q ⊕ X) where
  D b := L.pack (premise qs (if b then L.pin ∘ u else L.pin ∘ l))
  C b := L.pack (if b then L.map D else L.map C)

theorem plain_iff (qs : List Q) (l u : Q → Pin bit X) (C D : Constraint bit (Q ⊕ X)) :
    (L.plain qs l u C D).Yes ↔
      Answer qs (L.pin ∘ l) (L.pin ∘ u) (L.map C) (L.map D) := by
  simp [Plain.Yes,plain,Answer,Bool.forall_bool,Satisfies,L.packed]

theorem correct (qs : List Q) (xs : List X) (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs)
    (diff : ∀ q, (l q).head ≠ (u q).head)
    (sep : ∀ v w i j, ports l v i = ports l v j → ports u w i = ports u w j → i = j) :
    (L.plain qs l u C D).Yes ↔ Answer qs l u C D := by
  rw [plain_iff,answer_iff L.a L.nullary qs xs allQ allX (L.heads diff) (L.separate sep),
    answer_iff false rfl qs xs allQ allX diff sep]
  exact ⟨L.backward,L.forward⟩

theorem convert {T : Type} {s : T → Nat} (K : Code s)
    (qs : List Q) (xs : List X) (allQ : ∀ q, q ∈ qs) (allX : ∀ x, x ∈ xs)
    {p q : Q → Pin s X} {A B : Constraint s (Q ⊕ X)}
    (opp : ∀ j, K.stop (p j).head ≠ K.stop (q j).head)
    (sep : ∀ v w i j, ports p v i = ports p v j → ports q w i = ports q w j → i = j) :
    (L.plain qs (K.side p q) (K.side q p) (K.out p A) (K.out q B)).Yes ↔
      Answer qs p q A B :=
  (L.correct qs xs allQ allX (K.heads opp) (K.separate opp sep)).trans
    (K.correct K.base (K.nullary K.base K.base_stop) qs xs allQ allX opp sep)

end JCA.BinaryCode.Branching
