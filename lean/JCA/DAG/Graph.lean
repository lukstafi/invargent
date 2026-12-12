import JCA.DAG.Saturation
import JCA.Terms

namespace JCA.DAG
variable {S X I J : Type} {rank : S → Nat}

inductive Gate (rank : S → Nat) (X I : Type) where
  | input (x : X)
  | node (f : S) (args : Fin (rank f) → I)

namespace Gate

def map (h : I → J) : Gate rank X I → Gate rank X J
  | .input x => .input x
  | .node f a => .node f (fun i => h (a i))

def term (t : I → Pattern rank X) : Gate rank X I → Pattern rank X
  | .input x => .hole x
  | .node f a => .node f (fun i => t (a i))

def value (η : X → Tree rank) (t : I → Tree rank) : Gate rank X I → Tree rank
  | .input x => η x
  | .node f a => .node f (fun i => t (a i))

def children : Gate rank X I → List I
  | .input _ => []
  | .node _ a => List.ofFn a

@[simp] theorem children_node {j : I} {f : S} {a : Fin (rank f) → I} :
    j ∈ (Gate.node (X := X) f a).children ↔ ∃ i, a i = j := List.mem_ofFn

theorem eval_term (t : I → Pattern rank X) (η : X → Tree rank) (g : Gate rank X I) :
    (g.term t).eval η = g.value η (fun i => (t i).eval η) := by cases g <;> rfl

theorem smaller (η : X → Tree rank) (v : I → Tree rank) {g : Gate rank X I} {j : I}
    (h : j ∈ g.children) : (v j).nodes < (g.value η v).nodes := by
  cases g with
  | input => contradiction
  | node f a =>
    obtain ⟨i,rfl⟩ := children_node.mp h
    exact Tree.smaller (g := f) (fun b => v (a b)) i

end Gate

abbrev Edges (I : Type) := List (I × I)

def Satisfied (D : Edges I) (v : I → Tree rank) := ∀ e ∈ D, v e.1 = v e.2

structure Graph (rank : S → Nat) (X I : Type) where
  space : Space I
  read : I → Gate rank X I

namespace Graph
variable (G : Graph rank X I)

/-- Tree semantics of a numbered table. Only the specification and the
    correctness proof use expanded trees. -/
def Denotes (t : I → Pattern rank X) := ∀ i, t i = (G.read i).term t

def Assigns (η : X → Tree rank) (v : I → Tree rank) :=
  ∀ i, v i = (G.read i).value η v

structure Model (D : Edges I) (η : X → Tree rank) (v : I → Tree rank) : Prop where
  gates : G.Assigns η v
  active : Satisfied D v

def Consistent (D : Edges I) := ∃ η v, G.Model D η v

def Entails (D C : Edges I) := ∀ η v, G.Model D η v → Satisfied C v

variable {G} {v w : I → Tree rank} {η : X → Tree rank}

theorem Denotes.assigns {t : I → Pattern rank X} (h : G.Denotes t) (η : X → Tree rank) :
    G.Assigns η (fun i => (t i).eval η) := by
  intro i
  exact (congrArg (Pattern.eval η) (h i)).trans (Gate.eval_term ..)

theorem Assigns.decreases (h : G.Assigns η v) {i j : I}
    (m : j ∈ (G.read i).children) : (v j).nodes < (v i).nodes := by
  rw [h i]
  exact Gate.smaller η v m

theorem Assigns.unique (h : G.Assigns η v) (s : G.Assigns η w) : v = w := by
  funext i
  induction i using (measure fun i => (v i).nodes).wf.induction with
  | h i ih =>
    rw [h i,s i]
    cases eq : G.read i with
    | input => rfl
    | node f a =>
      rw [Gate.value,Gate.value]
      congr 1
      funext b
      exact ih (a b) (h.decreases (by rw [eq]; exact Gate.children_node.mpr ⟨b,rfl⟩))

end Graph
end JCA.DAG
