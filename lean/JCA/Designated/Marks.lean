import JCA.Designated.Candidate

namespace JCA.Designated.Marks
open Pattern

variable {S X : Type} {rank : S → Nat}

/-- Only explicit constructor occurrences in the matrix are protected.
    The value of a variable is free to shrink. -/
def written : Pattern rank X → List (Pattern rank X)
  | .hole _ => []
  | .node g args => node g args :: (List.ofFn fun i => written (args i)).flatten

def syntaxNodes (E : Constraint rank X) :=
  E.flatMap fun e => written e.lhs ++ written e.rhs

def root : Pattern rank X → Option S
  | .hole _ => none
  | .node g _ => some g

def symbols : Tree rank → List S
  | .node g args => g :: (List.ofFn fun i => symbols (args i)).flatten

def letters (base : Tree rank) (ts : List (Pattern rank X)) :=
  symbols base ++ ts.filterMap root

def UsesOnly (ss : List S) : Pattern rank X → Prop
  | .hole _ => True
  | .node g args => g ∈ ss ∧ ∀ i, UsesOnly ss (args i)

theorem uses_lift (ts : List (Pattern rank X)) (base : Tree rank) :
    UsesOnly (letters base ts) (lift (X := X) base) := by
  suffices ∀ ss, symbols base ⊆ ss → UsesOnly ss (lift (X := X) base) from
    this _ (fun _ h => List.mem_append_left _ h)
  induction base with
  | node g args ih =>
    intro ss sub
    refine ⟨sub (.head _),fun i => ih i _ ?_⟩
    intro x m
    exact sub (.tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩))

variable [DecidableEq S] [DecidableEq X] (base : Tree rank)
    (M : List (Pattern rank X))

attribute [local instance] Decision.termEq

def shrink : Pattern rank X → Pattern rank X
  | .hole x => hole x
  | .node g args =>
    if node g args ∈ M then node g (fun i => shrink (args i)) else lift base

/-- Rebuild a construction over generators G. Test membership of the
    constructed value, while keeping the generator names in the syntax. -/
def rebuild (G : X → Pattern rank X) : Pattern rank X → Pattern rank X
  | .hole x => hole x
  | .node g args =>
    if (node g args).sub G ∈ M then node g (fun i => rebuild G (args i)) else lift base

theorem rigid (x : X) : shrink base M (hole x) = hole x := rfl

theorem rebuild_scope (G : X → Pattern rank X) {p : Pattern rank X} {x}
    (h : occurs x (rebuild base M G p)) : occurs x p := by
  induction p with
  | hole => exact h
  | node g args ih =>
    rw [rebuild] at h
    split at h
    · obtain ⟨i,o⟩ := h
      exact ⟨i,ih i o⟩
    · exact (no_lift _ _ h).elim

theorem shrink_eq (p : Pattern rank X) : shrink base M p = rebuild base M hole p := by
  induction p with
  | hole => rfl
  | node g args ih => simp only [shrink,rebuild,sub_id,ih]

theorem commute (G : X → Pattern rank X) (p : Pattern rank X) :
    (rebuild base M G p).sub (fun x => shrink base M (G x)) = shrink base M (p.sub G) := by
  induction p with
  | hole => rfl
  | node g args ih =>
    rw [rebuild,sub,shrink]
    split
    · rw [sub]
      exact congrArg (node g) (funext ih)
    · exact sub_lift _ _

theorem preserve (V : X → Pattern rank X) (p : Pattern rank X)
    (marked : ∀ t ∈ written p, t.sub V ∈ M) :
    p.sub (fun x => shrink base M (V x)) = shrink base M (p.sub V) := by
  induction p with
  | hole => rfl
  | node g args ih =>
    have here := marked (node g args) (.head _)
    rw [sub] at here
    rw [sub,sub,shrink,if_pos here]
    refine congrArg (node g) (funext ?_)
    intro i
    exact ih i (fun t m => marked t (.tail _
      (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,m⟩)))

theorem unifies {E : Constraint rank X} {V : X → Pattern rank X} (ok : Unifies E V)
    {ts : List (Pattern rank X)} (cover : syntaxNodes E ⊆ ts) :
    Unifies E (fun x => shrink base (ts.map (sub V)) (V x)) := by
  intro e m
  have hit (p) (h : p ∈ written e.lhs ++ written e.rhs) :
      p.sub V ∈ ts.map (sub V) :=
    List.mem_map.mpr ⟨p,cover (List.mem_flatMap.mpr ⟨e,m,h⟩),rfl⟩
  rw [preserve base _ V e.lhs (fun p h => hit p (List.mem_append_left _ h)),
    preserve base _ V e.rhs (fun p h => hit p (List.mem_append_right _ h)),ok e m]

end JCA.Designated.Marks
