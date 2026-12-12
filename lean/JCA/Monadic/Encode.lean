import JCA.Monadic.Ranked

namespace JCA.Monadic
open Words

variable {S X H : Type} {rank : S → Nat}

def literal {A X : Type} (w : List A) : List (Token A X) := w.map Sum.inl

theorem eval_literal {A X : Type} (w : List A) (σ : X ⊕ Nat → List A) :
    Words.eval σ (literal w) = w := by
  induction w <;> simp [literal,Words.eval] at * <;> assumption

variable (U : X → Prop) [DecidablePred U] (tips : X → Leaf (Const rank) H)
    (σ : X → List (Letter rank))

/-- An input has an empty prefix. All other occurrences of the same
    coordinate share one word unknown across every premise and goal. -/
def slot (i : X) : List (Token (Letter rank) X) :=
  if U i then [] else [.inr (.inl i)]

def chosen (i : X) : Flat rank H := ⟨if U i then [] else σ i,tips i⟩

def tuple (i : X) := rebuild (chosen U tips σ i)

def encode (p : Flat rank X) : Entry (Letter rank) (Const rank) H X :=
  match p.leaf with
  | .inl z => ⟨literal p.word,.inl z⟩
  | .inr i => ⟨literal p.word ++ slot U i,tips i⟩

theorem expand_encode (p : Flat rank X) (τ : Nat → List (Letter rank)) :
    expand σ τ (encode U tips p) =
    match p.leaf with
    | .inl z => ⟨p.word,.inl z⟩
    | .inr i => ⟨p.word ++ (chosen U tips σ i).word,tips i⟩ := by
  obtain ⟨w,z|i⟩ := p
  · simp [expand,encode,eval_literal]
  · by_cases inp : U i <;> simp [expand,encode,slot,chosen,eval_literal,inp]

variable (mono : Mono rank)

def side (p : Pattern rank X) := encode U tips (flatten mono p)

def rows (es : Constraint rank X) :=
  es.map fun e => (side U tips mono e.lhs,side U tips mono e.rhs)

theorem closed (es : Constraint rank X) : Scoped 0 (rows U tips mono es) := by
  intro σ τ ρ _
  simp only [rows,realize,List.map_map,Function.comp_def,side,expand_encode]

theorem side_value (θ : H → Value rank) (p : Pattern rank X) (τ) :
    ground ((expand σ τ (side U tips mono p)).value θ) =
      p.eval (fun i => (tuple U tips σ i).eval (ground ∘ θ)) := by
  unfold side
  conv => rhs; rw [← tree_roundtrip mono p]
  generalize flatten mono p = q
  have evaluate (u : Flat rank X) :
      ground ((expand σ τ (encode U tips u)).value θ) =
        (rebuild u).eval (fun i => (tuple U tips σ i).eval (ground ∘ θ)) := by
    obtain ⟨w,z|i⟩ := u
    · rw [expand_encode]
      simp only [rebuild,eval_spell,Term.value,ground_add]
      congr 1
      change Tree.node z.val _ = Tree.node z.val _
      congr 1
      funext j
      exact nullary z j
    · rw [expand_encode]
      simp only [rebuild,eval_spell,Pattern.eval]
      rw [tuple,eval_rebuild]
      simp only [Term.value,ground_add,apply_append,chosen]
  exact evaluate q

end JCA.Monadic
