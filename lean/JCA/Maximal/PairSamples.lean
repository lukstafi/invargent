import JCA.Maximal.Difference

namespace JCA.Maximal.Samples
open Pattern
variable {S X Y : Type} {rank : S → Nat} {n : Nat}

/-- Positive arity supplies a different tree for each natural number.
    Only the first child grows at every step. -/
structure Tower (rank : S → Nat) where
  base : Tree rank
  a : S
  f : S
  diff : a ≠ f
  pos : 0 < rank f

def tower (A : Alphabet rank) [DecidableEq S] (f : S) (pos : 0 < rank f) : Tower rank :=
  if h : A.first = f then
    ⟨A.base,A.second,f,fun e => A.diff (h.trans e.symm),pos⟩
  else ⟨A.base,A.first,f,h,pos⟩

namespace Tower
variable (d : Tower rank)

def alphabet : Alphabet rank := ⟨d.base,d.a,d.f,d.diff⟩

def code : Nat → Tree rank
  | 0 => .node d.a (fun _ => d.base)
  | k+1 => .node d.f (fun i => if i.val = 0 then code k else d.base)

theorem disjoint (k) : d.code 0 ≠ d.code (k+1) :=
  fun eq => d.diff (Tree.node.inj eq).1

theorem injective {k l} (eq : d.code k = d.code l) : k = l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => rfl
    | succ l => exact (d.disjoint l eq).elim
  | succ k ih =>
    cases l with
    | zero => exact (d.disjoint k eq.symm).elim
    | succ l =>
      have child : d.code k = d.code l :=
        congrFun (eq_of_heq (Tree.node.inj eq).2) ⟨0,d.pos⟩
      exact congrArg Nat.succ (ih child)

variable [DecidableEq X] (Q : Tuple rank n X)

def tests : Bool → X → Tree rank
  | false, _ => d.code 0
  | true, x => d.code (tag Q x + 1)

theorem separates : Separates Q (d.tests Q) := by
  constructor
  · intro x _ g
    by_cases eq : d.a = g
    · exact ⟨true,fun _ h => d.diff (eq.trans (Tree.node.inj h).1.symm)⟩
    · exact ⟨false,fun _ h => eq (Tree.node.inj h).1⟩
  · intro x y vx vy h
    have eq : tag Q x = tag Q y := Nat.succ.inj (d.injective (h true))
    let xs := Thesis.Tuples.holes (Certificate.names n) Q
    have hit (z) (v : Visible Q z) : xs[tag Q z]? = some z := by
      obtain ⟨i,o⟩ := v
      exact idx (List.mem_flatMap.mpr ⟨i,Certificate.mem_names i,(mem_vars ..).mpr o⟩)
    exact Option.some.inj ((hit x vx).symm.trans (by rw [eq,hit y vy]))

/-- Two ground rows force exactly the original projection among all
    pattern upper bounds. The first row is constant at every residual.
    The second row encodes sharing by distinct positive chain lengths. -/
theorem two (P : Tuple rank n Y) :
    Above (inst P) (inst Q) ↔
      inst P (row Q (d.tests Q false)) ∧ inst P (row Q (d.tests Q true)) := by
  rw [covers_iff d.alphabet (d.separates Q)]
  exact ⟨fun h => ⟨h false,h true⟩,fun h i => by cases i; exact h.1; exact h.2⟩

theorem recover [DecidableEq S] :
    inst (join (ground (row Q (d.tests Q false))) (ground (row Q (d.tests Q true)))) =
      inst Q := by
  let P := join (ground (row Q (d.tests Q false))) (ground (row Q (d.tests Q true)))
  have iff (H : Type) (T : Tuple rank n H) : Above (inst T) (inst P) ↔ Above (inst T) (inst Q) := by
    unfold P
    rw [join_iff d.alphabet,ground_iff d.base,ground_iff d.base,d.two]
  exact ((iff _ P).mp (.refl _)).eq ((iff _ Q).mpr (.refl _))

def counterexample [DecidableEq S] [DecidableEq Y] (P : Tuple rank n Y) :=
  difference d.base P Q (d.tests Q) [false,true]

theorem counterexample_iff [DecidableEq S] [DecidableEq Y] (P : Tuple rank n Y) :
    d.counterexample Q P = none ↔ Above (inst P) (inst Q) :=
  difference_none d.base P d.alphabet (d.separates Q) (by decide)

end Tower

theorem single_insufficient (A : Alphabet rank) (Q : Tuple rank n X)
    {x} (used : Visible Q x) (θ : X → Tree rank) :
    ¬ Exact Q (fun _ : Unit => θ) := by
  intro e
  cases h : θ x with
  | node g args =>
    obtain ⟨_,bad⟩ := (necessary A e).varies x used g
    exact bad args h

end JCA.Maximal.Samples
