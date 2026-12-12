import JCA.BinaryCode.Correct
import JCA.RationalWire.Pack

namespace JCA.BinaryCode
open RationalReplay

structure Branching {S : Type} (r : S → Nat) where
  a : S
  nullary : r a = 0
  f : S
  wide : 2 ≤ r f

namespace Branching

variable {S X Q A : Type} {r : S → Nat} (L : Branching r)

def pad (z l u : A) (i : Fin (r L.f)) :=
  if i.val = 0 then l else if i.val = 1 then u else z

def constArgs (i : Fin (r L.a)) : A := Fin.elim0 (Fin.cast L.nullary i)

def make : (g : Bool) → (Fin (bit g) → Pattern r X) → Pin r X
  | false, _ => ⟨L.a,L.constArgs⟩
  | true, xs => ⟨L.f,L.pad (.node L.a L.constArgs) (xs ⟨0,by decide⟩) (xs ⟨1,by decide⟩)⟩

def build : (g : Bool) → (Fin (bit g) → Rational.Tree r) → Rational.Tree r
  | false, _ => .node L.a L.constArgs
  | true, xs => .node L.f (L.pad (.node L.a L.constArgs) (xs ⟨0,by decide⟩) (xs ⟨1,by decide⟩))

theorem eval_constant (v : X → Rational.Tree r) :
    Rational.eval v (.node L.a L.constArgs) = Rational.Tree.node L.a L.constArgs := by
  rw [Rational.eval]
  apply congrArg
  funext i
  exact Fin.elim0 (Fin.cast L.nullary i)

theorem make_val (g : Bool) (args : Fin (bit g) → Pattern r X) (v : X → Rational.Tree r) :
    (L.make g args).val v = L.build g (fun i => Rational.eval v (args i)) := by
  cases g with
  | false => exact L.eval_constant v
  | true =>
    simp only [make,Pin.val,build]
    apply congrArg
    funext i
    unfold pad
    split
    · rfl
    · split
      · rfl
      · exact L.eval_constant v

def template : Template bit r := fun g => L.make g Pattern.hole

noncomputable def encode := Template.encode L.template

theorem encode_node (g : Bool) (args : Fin (bit g) → B) :
    L.encode (Rational.Tree.node g args) = L.build g (L.encode ∘ args) := by
  unfold encode
  rw [Template.encode_node,template,make_val]
  rfl

def term : Term X → Pattern r X
  | .hole x => .hole x
  | .node g args => (L.make g (fun i => term (args i))).term

def pin (p : Pin bit X) := L.make p.head (fun i => L.term (p.args i))

def map (C : Constraint bit X) : Constraint r X :=
  C.map fun e => ⟨L.term e.lhs,L.term e.rhs⟩

theorem eval_node (g : Bool) (args : Fin (bit g) → Term X) (v : X → Rational.Tree r) :
    Rational.eval v (L.term (.node g args)) =
      L.build g (fun i => Rational.eval v (L.term (args i))) := by
  rw [term]
  exact L.make_val _ _ _

theorem encode_term (p : Term X) (v : X → B) :
    Rational.eval (L.encode ∘ v) (L.term p) = L.encode (Rational.eval v p) := by
  induction p with
  | hole => rfl
  | node g args ih =>
    rw [eval_node,Rational.eval,encode_node]
    exact congrArg _ (funext ih)

theorem encode_port (p : Q → Pin bit X) (v : X → B) (q : Q) :
    ports (L.pin ∘ p) (L.encode ∘ v) q = L.encode (ports p v q) :=
  L.encode_term (p q).term v

theorem encode_row {p : Q → Pin bit X} {C : Constraint bit (Q ⊕ X)} {v : X → B}
    (h : Row p C v) : Row (L.pin ∘ p) (L.map C) (L.encode ∘ v) := by
  rw [Row,funext (L.encode_port p v)]
  have env : Sum.elim (fun q => L.encode (ports p v q)) (L.encode ∘ v) =
      L.encode ∘ Sum.elim (ports p v) v := by
    funext x; cases x <;> rfl
  rw [env]
  intro e he
  obtain ⟨old,mem,rfl⟩ := List.mem_map.mp he
  simp only [encode_term,h old mem]

theorem forward {l u : Q → Pin bit X} {C D : Constraint bit (Q ⊕ X)}
    (h : Joint l u C D) : Joint (L.pin ∘ l) (L.pin ∘ u) (L.map C) (L.map D) := by
  obtain ⟨v,w,a,b,g⟩ := h
  refine ⟨_,_,L.encode_row a,L.encode_row b,?_⟩
  intro x
  apply Template.generated L.template _ (g x)
  intro q
  rw [← show (ports (L.pin ∘ l) (L.encode ∘ v) q) =
    Template.encode L.template (ports l v q) from L.encode_port l v q,
    ← show (ports (L.pin ∘ u) (L.encode ∘ w) q) =
    Template.encode L.template (ports u w q) from L.encode_port u w q]
  exact (GeneratedF.slot q).generated

end Branching
end JCA.BinaryCode
