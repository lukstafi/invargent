import JCA.RationalWire.Test

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

def fieldVal (s : Trace X) (i : Idx) : Field → T X
  | .tail => s.tail i
  | .mid => s.mid i
  | .stamp => s.stamp i
  | .exit => s.exit i

/-- Both observations may use the same values on fields. Each test
    occurrence has its own pair of prescribed results. -/
def fill (b : Bool) (v : X → T X) (tr : Monitor X → Trace X) : Val X
  | .inl x => v x
  | .inr (m,.inl (f,i)) => fieldVal (tr m) i f
  | .inr (m,.inr t) =>
    if b = m.flip then firstView m (tr m) (v m.watch) t else secondView (tr m) t

variable (v w : X → T X) (tr : Monitor X → Trace X)

theorem local_fill (b : Bool) (m : Monitor X) :
    localTrace (fill b v tr) m = tr m := rfl

theorem trace_fill : trace (fill false v tr) (fill true w tr) = tr := by
  funext m
  rw [trace,local_fill,local_fill]
  split <;> rfl

theorem tests_fill (b : Bool) : Tests b (fill b v tr) := by
  intro m t
  by_cases eq : b = m.flip
  · rw [decide_eq_true eq,first_eq,local_fill]
    exact if_pos eq
  · rw [decide_eq_false eq,second_eq,local_fill]
    exact if_neg eq

def Complete (G : T X → T X → Prop) (v w : X → T X) (tr : Monitor X → Trace X) :=
  ∀ m, Check G m (watch v w m) (tr m) ∧
    ∀ j, G ((tr m).stamp j) ((tr m).stamp j) ∧ G ((tr m).exit j) ((tr m).exit j) ∧
      G ((tr m).tail j) ((tr m).tail j) ∧ G ((tr m).mid j) ((tr m).mid j)

theorem fill_related {G : T X → T X → Prop} (base : ∀ x, G (v x) (w x))
    (ok : Complete G v w tr) (u : Wire X) :
    G (fill false v tr u) (fill true w tr u) := by
  rcases u with x|⟨m,⟨f,i⟩|t⟩
  · exact base x
  · obtain ⟨a,b,c,d⟩ := (ok m).2 i
    cases f
    · exact c
    · exact d
    · exact b
    · exact a
  · have h := (ok m).1
    cases t with
    | forward i j u =>
      cases e : m.flip <;> simpa [orient,e,fill,firstView,secondView] using h.forward i j u
    | backward i j u =>
      cases e : m.flip <;> simpa [orient,e,fill,firstView,secondView] using h.backward i j u
    | cross j u =>
      cases e : m.flip <;> simpa [orient,e,fill,firstView,secondView,watch] using h.cross j u

end JCA.RationalWire
