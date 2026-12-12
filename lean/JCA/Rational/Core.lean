import Std

namespace JCA.Rational
variable {S I : Type} {rank : S → Nat}

abbrev View (S : Type) := List Nat → Option S

def layer {rank : S → Nat} (f : S) (args : Fin (rank f) → View S) : View S
  | [] => some f
  | i :: rest => if h : i < rank f then args ⟨i,h⟩ rest else none

def Closed (rank : S → Nat) (xs : List (View S)) :=
  ∀ u ∈ xs, ∃ (f : S) (args : Fin (rank f) → View S),
    u = layer f args ∧ ∀ i, args i ∈ xs

def Regular (rank : S → Nat) (t : View S) :=
  ∃ xs, t ∈ xs ∧ Closed rank xs

abbrev Tree (rank : S → Nat) := {t : View S // Regular rank t}

theorem combine {X : Type} (xs : List X) (ts : X → List (View S))
    (ok : ∀ i, Closed rank (ts i)) : Closed rank (xs.flatMap ts) := by
  intro u mem
  obtain ⟨i,m,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨f,args,e,cl⟩ := ok i u h
  exact ⟨f,args,e,fun j => List.mem_flatMap.mpr ⟨i,m,cl j⟩⟩

theorem regular_layer (f : S) (args : Fin (rank f) → Tree rank) :
    Regular rank (layer f (fun j => (args j).val)) := by
  obtain ⟨ts,h⟩ := Classical.skolem.mp (fun j => (args j).property)
  let is := List.ofFn fun i : Fin (rank f) => i
  refine ⟨_ :: is.flatMap ts,List.Mem.head _,?_⟩
  intro u m
  rcases List.mem_cons.mp m with rfl|mem
  · exact ⟨f,_,rfl,fun i => .tail _ (List.mem_flatMap.mpr
      ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,(h i).1⟩)⟩
  · obtain ⟨g,ys,e,ok⟩ := combine is ts (fun i => (h i).2) _ mem
    exact ⟨g,ys,e,fun i => .tail _ (ok i)⟩

namespace Tree

def node (f : S) (args : Fin (rank f) → Tree rank) : Tree rank :=
  ⟨layer f (fun i => (args i).val),regular_layer f args⟩

@[ext] theorem ext {u v : Tree rank} (h : ∀ path, u.val path = v.val path) : u = v :=
  Subtype.ext (funext h)

@[simp] theorem root (f : S) (args : Fin (rank f) → Tree rank) :
    (node f args).val [] = some f := rfl

@[simp] theorem child (f : S) (args : Fin (rank f) → Tree rank) (i : Fin (rank f))
    (path : List Nat) : (node f args).val (i.val :: path) = (args i).val path :=
  dif_pos i.isLt

theorem node.inj {f g : S} {a : Fin (rank f) → Tree rank} {b : Fin (rank g) → Tree rank}
    (h : node f a = node g b) : f = g ∧ HEq a b := by
  obtain rfl := Option.some.inj ((root f a).symm.trans
    ((congrArg (fun t : Tree rank => t.val []) h).trans (root g b)))
  refine ⟨rfl,heq_of_eq ?_⟩
  funext i
  apply ext
  intro path
  rw [← child f a i,← child f b i,h]

theorem cases (u : Tree rank) : ∃ f args, u = node f args := by
  obtain ⟨xs,m,cl⟩ := u.property
  obtain ⟨f,args,e,h⟩ := cl u.val m
  exact ⟨f,fun i => ⟨args i,xs,h i,cl⟩,Subtype.ext e⟩

end Tree

end JCA.Rational
