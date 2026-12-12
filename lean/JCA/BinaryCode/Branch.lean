import JCA.BinaryCode.Syntax
import JCA.BinaryCode.Coiter

namespace JCA.BinaryCode

variable {S : Type} {r : S → Nat}

def Below (t : B) (u : Branch r B) := ∀ i, Desc (u.2 i) t

theorem Below.up {t w : B} {u : Branch r B} (h : Below w u) (smaller : Desc w t) : Below t u :=
  fun i => .trans (h i) smaller

/-- Two branches expose one constructor with pointwise related children. -/
inductive Paired (G : B → B → Prop) : Branch r B → Branch r B → Prop where
  | node (f : S) (xs ys : Fin (r f) → B) (rel : ∀ i, G (xs i) (ys i)) :
    Paired G ⟨f,xs⟩ ⟨f,ys⟩

def render (d : B → Rational.Tree r) (s : Branch r B) :=
  Rational.Tree.node s.1 fun i => d (s.2 i)

def leaf (f : S) (h : r f = 0) : Branch r B :=
  ⟨f,fun i => Fin.elim0 (Fin.cast h i)⟩

theorem render_leaf (d : B → Rational.Tree r) (f : S) (h : r f = 0)
    (args : Fin (r f) → Rational.Tree r) :
    render d (leaf f h) = Rational.Tree.node f args := by
  apply congrArg (Rational.Tree.node (rank := r) f)
  funext i
  exact Fin.elim0 (Fin.cast h i)

namespace Code
variable (K : Code r)

open Classical in
/-- A failed wrapper defaults to its associated stop constant. Positions
    reserved for active symbols have no stop and use the base constant. -/
noncomputable def fallback (k : Nat) : Branch r B :=
  if h : ∃ f, K.stop f = true ∧ K.tag f = k then
    leaf h.choose (K.nullary _ h.choose_spec.1)
  else leaf K.base (K.nullary _ K.base_stop)

theorem fallback_tag {f : S} (h : K.stop f = true) :
    K.fallback (K.tag f) = leaf f (K.nullary f h) := by
  have ok : ∃ g, K.stop g = true ∧ K.tag g = K.tag f := ⟨f,h,rfl⟩
  rw [fallback,dif_pos ok]
  have congr {x y : S} (e : x = y) (a : r x = 0) (b : r y = 0) :
      leaf x a = leaf y b := by subst y; rfl
  exact congr (K.inj ok.choose_spec.2) _ _

theorem below_fallback (t : B) (k : Nat) : Below t (K.fallback k) := by
  unfold fallback
  split
  · rename_i h
    exact fun i => Fin.elim0 (Fin.cast (K.nullary h.choose h.choose_spec.1) i)
  · exact fun i => Fin.elim0 (Fin.cast (K.nullary K.base K.base_stop) i)

theorem paired_fallback (G : B → B → Prop) (k : Nat) :
    Paired G (K.fallback k) (K.fallback k) := by
  unfold fallback
  split
  · rename_i h
    exact .node _ _ _ (fun i => Fin.elim0 (Fin.cast (K.nullary h.choose h.choose_spec.1) i))
  · exact .node _ _ _ (fun i => Fin.elim0 (Fin.cast (K.nullary K.base K.base_stop) i))

open Classical in
noncomputable def identify (seen : Nat → Prop) : Option S :=
  if h : ∃ f, seen (K.tag f) then some h.choose else none

theorem identify_tag (f : S) : K.identify (fun k => k = K.tag f) = some f := by
  have h : ∃ g, K.tag g = K.tag f := ⟨f,rfl⟩
  rw [identify,dif_pos h,K.inj h.choose_spec]

end Code
end JCA.BinaryCode
