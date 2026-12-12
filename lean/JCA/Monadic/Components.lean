import JCA.Monadic.Terms

namespace JCA.Monadic
variable {V K A B C H : Type}

/-- Identify the ends of each edge. Every vertex starts in its own class. -/
def classes [DecidableEq V] : List (V × V) → V → V
  | [] => id
  | (x,y)::es =>
    let r := classes es
    let a := r x
    let b := r y
    fun z => let c := r z; if c = a then b else c

def ConstantOn (es : List (V × V)) (f : V → K) := ∀ p ∈ es, f p.1 = f p.2

variable [DecidableEq V]

theorem classes_ok (es : List (V × V)) : ConstantOn es (classes es) := by
  induction es with
  | nil => simp [ConstantOn]
  | cons p es ih =>
    obtain ⟨x,y⟩ := p
    rw [ConstantOn,List.forall_mem_cons]
    exact ⟨by simp [classes],fun q m => by simp only [classes,ih q m]⟩

theorem sameClass {es : List (V × V)} {f : V → K} (ok : ConstantOn es f) {x y}
    (same : classes es x = classes es y) : f x = f y := by
  induction es generalizing x y with
  | nil => exact congrArg f same
  | cons p es ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨edge,rest⟩ := List.forall_mem_cons.mp ok
    change f a = f b at edge
    have move {z} (e : classes es z = classes es a) := (ih rest e).trans edge
    simp only [classes] at same
    split at same <;> split at same
    · exact (move (by assumption)).trans (move (by assumption)).symm
    · exact (move (by assumption)).trans (ih rest same)
    · exact (ih rest same).trans (move (by assumption)).symm
    · exact ih rest same

def edges (es : Rows A C H) := es.map fun p => (p.1.leaf,p.2.leaf)

variable [DecidableEq H] [DecidableEq C]

def Linked (d : Rows A C H) (c : Rows B C H) :=
  ConstantOn (edges c) (classes (edges d))

def linked (d : Rows A C H) (c : Rows B C H) :=
  let rep := classes (edges d)
  (edges c).all fun p => decide (rep p.1 = rep p.2)

theorem linked_iff (d : Rows A C H) (c : Rows B C H) :
    linked d c ↔ Linked d c := by simp [linked,List.all_eq_true,Linked,ConstantOn]

theorem transfers {d : Rows A C H} {c : Rows B C H} (conn : Linked d c)
    {f : Leaf C H → K} (ok : ConstantOn (edges d) f) : ConstantOn (edges c) f :=
  fun p m => sameClass ok (conn p m)

end JCA.Monadic
