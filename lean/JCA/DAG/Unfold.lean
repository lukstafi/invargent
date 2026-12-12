import JCA.DAG.Dependencies

namespace JCA.DAG
variable {S X I : Type} {rank : S → Nat}

namespace Graph
variable (G : Graph rank X I)

def next (i : I) := (G.read i).children

def Ordered := WellFounded (Child G.next)

variable {G}

theorem Denotes.ordered {t : I → Pattern rank X} (h : G.Denotes t) (base : Tree rank) :
    G.Ordered :=
  Subrelation.wf (fun m => (h.assigns fun _ => base).decreases m)
    (measure fun i => ((t i).eval (fun _ => base)).nodes).wf

theorem at_child {i : I} {f : S} {a : Fin (rank f) → I} (e : G.read i = .node f a)
    (j : Fin (rank f)) : Child G.next (a j) i := by
  rw [Child,next,e]; exact Gate.children_node.mpr ⟨_,rfl⟩

namespace Ordered
variable (ok : G.Ordered)

noncomputable def expand : I → Pattern rank X :=
  WellFounded.fix (C := fun _ => Pattern rank X) ok fun i rec =>
    match e : G.read i with
    | .input x => .hole x
    | .node f a => .node f (fun j => rec (a j) (at_child e j))

theorem denotes : G.Denotes ok.expand := by
  intro i
  rw [expand,WellFounded.fix_eq]
  split <;> rename_i e <;> exact congrArg (Gate.term ok.expand) e.symm

end Ordered

theorem Denotes.unique {t s : I → Pattern rank X}
    (A : Alphabet rank) (h : G.Denotes t) (k : G.Denotes s) : t = s := by
  funext i
  apply Pattern.separate A
  intro η
  exact congrFun ((h.assigns η).unique (k.assigns η)) i

end Graph

namespace Gate

def permits [DecidableEq I] (ok : X → Bool) (seen : List I) :
    Gate rank X I → Bool
  | .input x => ok x
  | .node _ a => (List.ofFn a).all fun j => decide (j ∈ seen)

end Gate

namespace Graph
variable [DecidableEq I] (G : Graph rank X I)

/-- Mark a gate once all its descendants are permitted.
    Memoize in a list of indices rather than expanding a term. -/
def permitted (ok : X → Bool) : List I :=
  G.space.close fun seen i => (G.read i).permits ok seen

def Only (ok : X → Bool) (t : Pattern rank X) := ∀ x, t.occurs x → ok x

theorem permitted_iff {t : I → Pattern rank X} (h : G.Denotes t) (base : Tree rank)
    (ok : X → Bool) (i : I) : i ∈ G.permitted ok ↔ Only ok (t i) := by
  constructor
  · apply G.space.invariant _ (fun j => Only ok (t j)) _
    intro seen ih j test
    rw [h j]
    cases e : G.read j with
    | input x =>
      rw [e,Gate.permits] at test
      intro y occ
      rw [show y = x from occ]; exact test
    | node f a =>
      rw [e,Gate.permits] at test
      intro y occ
      obtain ⟨k,here⟩ := occ
      exact ih _ (of_decide_eq_true (List.all_eq_true.mp test _ (List.mem_ofFn.mpr ⟨k,rfl⟩))) y here
  · induction i using WellFounded.induction (h.ordered base) with
    | h j ih =>
      intro scope
      apply G.space.insert _
      rw [h j] at scope
      cases e : G.read j with
      | input x =>
        rw [e] at scope
        exact scope x rfl
      | node f a =>
        rw [e] at scope
        apply List.all_eq_true.mpr
        intro k m
        obtain ⟨l,rfl⟩ := List.mem_ofFn.mp m
        exact decide_eq_true (ih _ (at_child e l) fun x occ => scope x ⟨l,occ⟩)

end Graph
end JCA.DAG
