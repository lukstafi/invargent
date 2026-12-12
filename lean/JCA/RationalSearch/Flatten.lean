import JCA.RationalSearch.Compare
import JCA.Decision.Graph

namespace JCA.RationalSearch.Flatten
open Rational.Closure Merge
variable {S V : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq V]
    (D C : Constraint rank V)
attribute [local instance] Decision.termEq

abbrev terms := written (D ++ C) []
abbrev State := Fin (terms D C).length

def idx (p : Pattern rank V) (h : p ∈ terms D C) : State D C :=
  ⟨_,List.idxOf_lt_length h⟩

def row : (p : Pattern rank V) → p ∈ terms D C → List (Row rank (terms D C).length)
  | .hole _, _ => []
  | .node f args, h =>
    [⟨idx D C _ h,f,fun j => idx D C (args j) (child _ _ h j)⟩]

def edges (E : Constraint rank V) (subset : ∀ e ∈ E, e ∈ D ++ C) :
    List (Edge (terms D C).length) :=
  E.attach.map fun e =>
    let both := sides (D ++ C) [] (subset _ e.property)
    (idx D C e.val.lhs both.1,idx D C e.val.rhs both.2)

def program : Program rank (terms D C).length where
  rows := (terms D C).attach.flatMap fun p => row D C p.val p.property
  given := edges D C D (fun _ h => List.mem_append_left C h)
  asked := edges D C C (fun _ h => List.mem_append_right D h)

def assign (θ : V → Rational.Tree rank) (i : State D C) :=
  Rational.eval θ ((terms D C).get i)

theorem assign_idx (θ : V → Rational.Tree rank) (p : Pattern rank V) (h : p ∈ terms D C) :
    assign D C θ (idx D C p h) = Rational.eval θ p :=
  congrArg (Rational.eval θ) (recover h)

theorem edges_iff (z : State D C → Rational.Tree rank) (θ : V → Rational.Tree rank)
    (ok : ∀ p, ∀ h : p ∈ terms D C, z (idx D C p h) = Rational.eval θ p)
    (E : Constraint rank V) (subset : ∀ e ∈ E, e ∈ D ++ C) :
    (∀ p ∈ edges D C E subset, z p.1 = z p.2) ↔ Rational.Holds E θ := by
  simp only [edges,List.forall_mem_map,ok]
  constructor
  · exact fun h e m => h ⟨e,m⟩ (List.mem_attach _ _)
  · exact fun h e _ => h e.val e.property

theorem to_model {θ : V → Rational.Tree rank} (h : Rational.Holds D θ) :
    (program D C).Model (assign D C θ) := by
  refine ⟨?_,(edges_iff D C _ _ (assign_idx D C θ) D (fun _ m => List.mem_append_left C m)).mpr h⟩
  intro a m
  obtain ⟨⟨p,k⟩,_,member⟩ := List.mem_flatMap.mp m
  cases p with
  | hole => contradiction
  | node f args =>
    obtain rfl := List.mem_singleton.mp member
    simp only [assign_idx,Rational.eval]

def read (z : State D C → Rational.Tree rank) (base : Rational.Tree rank) (x : V) :=
  if h : .hole x ∈ terms D C then z (idx D C _ h) else base

theorem from_model {z : State D C → Rational.Tree rank} (h : (program D C).Model z)
    (base : Rational.Tree rank) (p : Pattern rank V) (m : p ∈ terms D C) :
    z (idx D C p m) = Rational.eval (read D C z base) p := by
  induction p with
  | hole x => rw [Rational.eval,read,dif_pos m]
  | node f args ih =>
    have mem : (⟨idx D C _ m,f,fun i => idx D C (args i) (child _ _ m i)⟩ :
        Row rank (terms D C).length) ∈ (program D C).rows :=
      List.mem_flatMap.mpr ⟨⟨_,m⟩,List.mem_attach _ _,List.Mem.head _⟩
    rw [h.1 _ mem,Rational.eval]
    exact congrArg (Rational.Tree.node f) (funext fun j => ih j (child _ _ m j))

end JCA.RationalSearch.Flatten
