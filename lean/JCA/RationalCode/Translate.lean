import JCA.RationalCode.Map
import JCA.RationalCode.Numerals

namespace JCA.RationalCode
open RationalTrees RationalReplay
variable {X Q : Type} [DecidableEq X] (xs : Binary.Cover X)

def pack (s : Symbol) (x : Rational.Tree rank) :=
  Rational.Tree.node s fun _ => x

def encodeRule : Rule (arity (X := X)) rank
  | .atom,_ => .inr ⟨.atom,id⟩
  | .fork,_ => .inr ⟨.fork,id⟩
  | .tick,_ => .inr ⟨.tick,id⟩
  | .cons,_ => .inr ⟨.cons,id⟩
  | .nil,_ => .inr ⟨.nil,id⟩
  | .tag m b i,_ => .inl (pack (.tag b) (numeral (number xs (.tag m b i))))
  | .clock m b i,_ => .inl (pack (.clock b) (numeral (number xs (.clock m b i))))
  | .payload m b i,_ => .inl (pack (.payload b) (numeral (number xs (.payload m b i))))

noncomputable def encode := Rule.map (encodeRule xs)

theorem encode_node (f : Letter X) (a : Fin (arity f) → T X) :
    encode xs (Rational.Tree.node f a) =
      Rational.Tree.node (head f) (children xs numeral f (encode xs ∘ a)) := by
  unfold encode
  rw [Rule.map_node]
  cases f <;> rfl

theorem encode_generated {l r : Q → T X} {x y} (h : Generated l r x y) :
    Generated (encode xs ∘ l) (encode xs ∘ r) (encode xs x) (encode xs y) := by
  apply Rule.generated (encodeRule xs) _ h
  intro f _ _ _
  cases f <;> rfl

def Recognizes (s : Symbol) (x : Rational.Tree rank) (f : Letter X) :=
  head f = s ∧ arity f = 0 ∧ x = numeral (number xs f)

def constant (f : Letter X) (h : arity f = 0) : T X :=
  Rational.Tree.node f fun i => nomatch (h ▸ i : Fin 0)

/-- Valid wrappers restore the indexed constant. Malformed or infinite
    codes give an ordinary atom. Only the semantic inverse needs choice. -/
noncomputable def unbox (s : Symbol) (x : Rational.Tree rank) : T X := by
  classical
  exact if h : ∃ f, Recognizes xs s x f then constant h.choose h.choose_spec.2.1 else atom

theorem unpack (f : Letter X) (h : arity f = 0) (a : Fin (arity f) → T X) :
    unbox xs (head f) (numeral (number xs f)) = Rational.Tree.node f a := by
  have m : ∃ g, Recognizes xs (head f) (numeral (number xs f)) g := ⟨f,rfl,h,rfl⟩
  have eq : f = m.choose :=
    (Pins.letters xs).number_inj (numeral_inj m.choose_spec.2.2)
  rw [unbox,dif_pos m]
  have uniq (g : Letter X) (hg : arity g = 0) (e : f = g) :
      constant g hg = Rational.Tree.node f a := by
    subst g
    exact congrArg (Rational.Tree.node _) (funext fun i => nomatch (h ▸ i : Fin 0))
  exact uniq _ _ eq

theorem same_unbox {l r : Q → Rational.Tree rank} (fl : Fresh l) (fr : Fresh r)
    {x y} (gen : Generated l r x y) (s : Symbol) : unbox xs s x = unbox xs s y := by
  classical
  by_cases hx : ∃ f, Recognizes xs s x f
  · obtain ⟨f,_,_,rfl⟩ := hx
    rw [match_numeral fl gen]
  by_cases hy : ∃ f, Recognizes xs s y f
  · obtain ⟨f,_,_,rfl⟩ := hy
    rw [match_numeral fr (flip_generated gen)]
  rw [unbox,unbox,dif_neg hx,dif_neg hy]

noncomputable def decodeRule : Rule rank (arity (X := X))
  | .atom,_ => .inr ⟨.atom,id⟩
  | .fork,_ => .inr ⟨.fork,id⟩
  | .tick,_ => .inr ⟨.tick,id⟩
  | .cons,_ => .inr ⟨.cons,id⟩
  | .nil,_ => .inr ⟨.nil,id⟩
  | .tag b,a => .inl (unbox xs (.tag b) (a (0 : Fin 1)))
  | .clock b,a => .inl (unbox xs (.clock b) (a (0 : Fin 1)))
  | .payload b,a => .inl (unbox xs (.payload b) (a (0 : Fin 1)))
  | .zero,_ => .inl atom
  | .digit,_ => .inl atom

noncomputable def decode := Rule.map (decodeRule xs)

theorem decode_node (f : Letter X) (a : Fin (arity f) → Rational.Tree rank) :
    decode xs (Rational.Tree.node (head f) (children xs numeral f a)) =
      Rational.Tree.node f (decode xs ∘ a) := by
  unfold decode
  rw [Rule.map_node]
  cases f with
  | tag m b i => exact unpack xs (.tag m b i) rfl _
  | clock m b i => exact unpack xs (.clock m b i) rfl _
  | payload m b i => exact unpack xs (.payload m b i) rfl _
  | _ => rfl

theorem decode_generated {l r : Q → Rational.Tree rank} (fl : Fresh l) (fr : Fresh r)
    {x y} (h : Generated l r x y) :
    Generated (decode xs ∘ l) (decode xs ∘ r) (decode xs x) (decode xs y) := by
  apply Rule.generated (decodeRule xs) _ h
  intro f a b next
  cases f with
  | tag p | clock p | payload p =>
    simp only [decodeRule,same_unbox xs fl fr (next (0 : Fin 1))]
  | _ => rfl

theorem decode_encode (x : T X) : decode xs (encode xs x) = x := by
  apply Rational.Tree.bisim (fun a b => a = decode xs (encode xs b)) _ rfl
  rintro _ y rfl
  obtain ⟨f,args,rfl⟩ := Rational.Tree.cases y
  rw [encode_node,decode_node]
  exact ⟨f,_,args,rfl,rfl,fun _ => rfl⟩

end JCA.RationalCode
