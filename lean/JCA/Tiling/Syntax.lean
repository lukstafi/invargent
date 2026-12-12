import JCA.Tiling.Equivalence
import JCA.BinarySignature
import JCA.Presentation

namespace JCA.Tiling
open TwoObservations Binary.Signature

variable {X Y S T' E C' A B : Type}
abbrev Term := TwoObservations.Tree

/-- The signature has precisely one constant and one binary constructor. -/
def alphabet : Alphabet arity := ⟨atom,false,true,by decide⟩

def decode : T → Ground
  | .node false _ => .atom
  | .node true f => .fork (decode (f ⟨0,by decide⟩)) (decode (f ⟨1,by decide⟩))

def encode : Ground → T
  | .atom => atom
  | .label x => nomatch x
  | .fork l r => pair (encode l) (encode r)

@[simp] theorem decode_encode (t : Ground) : decode (encode t) = t := by
  induction t with
  | atom => rfl
  | label x => nomatch x
  | fork l r ih jh =>
    change TwoObservations.Tree.fork (decode (encode l)) (decode (encode r)) = _
    rw [ih,jh]

@[simp] theorem encode_decode (t : T) : encode (decode t) = t := by
  induction t with
  | node g args ih =>
    cases g
    · rw [decode,encode,atom]
      congr 1; funext i; exact nomatch i
    · rw [decode,encode,pair]
      congr 1; funext i
      rcases two i with rfl | rfl <;> exact ih _

theorem decode_inj (p q : T) : decode p = decode q ↔ p = q := by
  constructor
  · intro h; simpa using congrArg encode h
  · exact congrArg decode

def write (f : X → Y) : Term X → Pattern arity Y
  | .atom => .node false (fun i => nomatch i)
  | .label x => .hole (f x)
  | .fork l r => .node true (fun i => if i.val = 0 then write f l else write f r)

def parse : Pattern arity X → Term X
  | .hole x => .label x
  | .node false _ => .atom
  | .node true f => .fork (parse (f ⟨0,by decide⟩)) (parse (f ⟨1,by decide⟩))

theorem written (f : X → Y) (u : Term X) (g : Y → T) :
    decode ((write f u).eval g) = observe (fun x => decode (g (f x))) u := by
  induction u with
  | atom | label => rfl
  | fork l r ih jh =>
    change TwoObservations.Tree.fork (decode ((write f l).eval g))
      (decode ((write f r).eval g)) = _
    rw [ih,jh];rfl

theorem parsed (p : Pattern arity X) (g : X → T) :
    decode (p.eval g) = observe (fun x => decode (g x)) (parse p) := by
  induction p with
  | hole => rfl
  | node b f ih =>
    cases b
    · rfl
    · exact congr (congrArg TwoObservations.Tree.fork (ih ⟨0,by decide⟩)) (ih ⟨1,by decide⟩)

open Binary (Cover)

/-- Use the first occurrence in a cover, even if a supplied list
    repeats a name. The proof field is erased at execution. -/
def locate (eq : DecidableEq X) (x : X) (xs : List X) (mem : x ∈ xs) :
    {i : Fin xs.length // xs.get i = x} :=
  match xs with
  | [] => nomatch mem
  | y::ys =>
    if h : y = x then ⟨⟨0,Nat.zero_lt_succ _⟩,h⟩
    else
      let r := locate eq x ys ((List.mem_cons.mp mem).resolve_left (Ne.symm h))
      ⟨r.val.succ,r.property⟩

def ix (a : Cover X) (eq : DecidableEq X) (x : X) :=
  (locate eq x a.items (a.complete x)).val

@[simp] theorem get_ix (a : Cover X) (eq : DecidableEq X) (x : X) :
    a.items.get (ix a eq x) = x := (locate eq x _ _).property

namespace Net

variable (N : Net S T' E C' A B)

abbrev Out := (Id N ⊕ E) × Bool
abbrev FactId (F : N.Facts) := {p : N.Expr × N.Expr // F p.1 p.2}

structure Index (F : N.Facts) where
  inputs : Cover N.Input
  outputs : Cover N.Out
  facts : Cover (N.FactId F)
  inputEq : DecidableEq N.Input
  outputEq : DecidableEq N.Out

variable {N} {F : N.Facts}

namespace Index
variable (J : N.Index F)

abbrev size := J.inputs.items.length + J.outputs.items.length
abbrev V := Fin J.size

def U (i : J.V) := i.val < J.inputs.items.length

def input (h : N.Input) : J.V := Fin.castAdd _ (ix J.inputs J.inputEq h)
def output (k : N.Out) : J.V := Fin.natAdd _ (ix J.outputs J.outputEq k)
def check (k : Id N) (j : Bool) : J.V := J.output (.inl k,j)
def transfer (e : E) (b : Bool) : J.V := J.output (.inr e,b)

def field : T' ⊕ C' × B → J.V
  | .inl t => J.check (.target t) false
  | .inr (c,b) => J.input (.raw (.target c b))

def premiseEq (row : Bool) (x : N.Input) : Eqn arity J.V :=
  ⟨.hole (J.input x),write J.input (N.rule row x)⟩

def conclusionEq (row : Bool) : N.Out → Eqn arity J.V
  | (.inl k,j) => ⟨.hole (J.check k j),
      .hole (if row = k.side then J.check k false else J.input (N.finalReg k j))⟩
  | (.inr e,b) => ⟨.hole (J.transfer e b),
      .hole (if row then J.check (N.dest e b) false else J.check (.privateCopy e) false)⟩

def factEq (p : N.FactId F) : Eqn arity J.V :=
  ⟨write J.field p.val.1,write J.field p.val.2⟩

def D (row : Bool) : Constraint arity J.V :=
  J.inputs.items.map (J.premiseEq row)

def C (row : Bool) : Constraint arity J.V :=
  J.outputs.items.map (J.conclusionEq row) ++ if row then J.facts.items.map J.factEq else []

def values (g : J.V → T) (x : N.Input) : Ground := decode (g (J.input x))

def result (g : J.V → T) : N.Output Empty where
  check k j := decode (g (J.check k j))
  transfer e b := decode (g (J.transfer e b))

theorem holdsList {Z : Type} (a : Cover Z) (f : Z → Eqn arity X) (g : X → T) :
    JCA.Holds (a.items.map f) g ↔
      ∀ z, decode ((f z).lhs.eval g) = decode ((f z).rhs.eval g) := by
  simp [JCA.Holds,decode_inj,a.complete]

theorem holds_D (row : Bool) (g : J.V → T) :
    JCA.Holds (J.D row) g ↔ N.Premise row (J.values g) := by
  rw [D,holdsList]
  simp only [premiseEq,Pattern.eval,written,Premise,values]
  rfl

theorem fields (g : J.V → T) (u : N.Expr) :
    decode ((write J.field u).eval g) =
      observe (N.read (J.values g) (J.result g).targets) u := by
  rw [written]
  congr 1
  funext x
  rcases x with t|⟨c,b⟩ <;> rfl

theorem holds_C (row : Bool) (g : J.V → T) :
    JCA.Holds (J.C row) g ↔ N.Conclusion F row (J.values g) (J.result g) := by
  have facts : JCA.Holds (if row then J.facts.items.map J.factEq else []) g ↔
      (row = true → N.Holds F (J.values g) (J.result g).targets) := by
    cases row with
    | false => simp [JCA.Holds]
    | true =>
      rw [if_pos rfl,holdsList]
      simp only [factEq,fields,true_implies]
      exact ⟨fun h p q w => h ⟨(p,q),w⟩,fun h w => h _ _ w.property⟩
  have both (p q : Constraint arity J.V) :
      JCA.Holds (p++q) g ↔ JCA.Holds p g ∧ JCA.Holds q g := by
    simp [JCA.Holds,List.mem_append,or_imp,forall_and]
  rw [C,both,holdsList,facts]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨?_,?_,h⟩
    · intro k j
      simpa only [conclusionEq,Pattern.eval,apply_ite,ite_self,result,values] using a (.inl k,j)
    · intro e b
      simpa only [conclusionEq,Pattern.eval,apply_ite,ite_self,result] using a (.inr e,b)
  · intro h
    refine ⟨?_,h.structureEq⟩
    rintro ⟨k|e,b⟩
    · simpa only [conclusionEq,Pattern.eval,apply_ite,ite_self,result,values] using h.check k b
    · simpa only [conclusionEq,Pattern.eval,apply_ite,ite_self,result] using h.transfer e b

end Index
end Net
end JCA.Tiling
