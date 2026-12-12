import JCA.Thesis.Height

/- A chain attaining the unfolded ground bound. The same final tree has
   a linear presentation as a conjunction of sharing equations. -/
namespace JCA.Thesis.Sharp
open Tuples

def rank (b : Bool) := if b then 2 else 0
abbrev T := Tree rank
abbrev P := Pattern rank (List Bool)

def two {A : Type} (x y : A) (i : Fin 2) := if i.val = 0 then x else y

def leaf : T := .node false (fun i => nomatch i)
def fork (x y : T) : T := .node true (two x y)

theorem fork_inj {x y u v : T} (h : fork x y = fork u v) : x = u ∧ y = v :=
  let eq := eq_of_heq (Tree.node.inj h).2
  ⟨congrFun eq (0 : Fin 2),congrFun eq (1 : Fin 2)⟩

def full : Nat → T
  | 0 => leaf
  | n+1 => fork (full n) (full n)

theorem fork_nodes (x y : T) : (fork x y).nodes = x.nodes + y.nodes + 1 := by
  change x.nodes + (y.nodes + 0) + 1 = _
  omega

theorem unfolded (n : Nat) : (full n).nodes + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [full,fork_nodes,Nat.pow_succ,← ih]
    omega

def tag (b : Bool) (x : List Bool) : P := .hole (b::x)
def branch (p q : P) : P := .node true (two (p.sub (tag false)) (q.sub (tag true)))

theorem node_eval {X : Type} (p q : Pattern rank X) (θ : X → T) :
    (Pattern.node true (two p q)).eval θ = fork (p.eval θ) (q.eval θ) := by
  unfold fork
  rw [Pattern.eval]
  congr 1
  funext j
  by_cases h : j.val = 0 <;> simp [two,h]

theorem branch_eval (p q : P) (θ : List Bool → T) :
    (branch p q).eval θ =
      fork (p.eval (fun x => θ (false::x))) (q.eval (fun x => θ (true::x))) := by
  rw [branch,node_eval,Pattern.eval_sub,Pattern.eval_sub]
  rfl

def Admits (p : P) (t : T) := ∃ θ, p.eval θ = t

theorem branch_iff {p q : P} {t : T} :
    Admits (branch p q) t ↔ ∃ x y, t = fork x y ∧ Admits p x ∧ Admits q y := by
  constructor
  · rintro ⟨θ,rfl⟩
    exact ⟨_,_,branch_eval p q θ,⟨_,rfl⟩,⟨_,rfl⟩⟩
  · rintro ⟨x,y,rfl,⟨θ,rfl⟩,⟨φ,rfl⟩⟩
    let χ : List Bool → T
      | [] => leaf
      | false::u => θ u
      | true::u => φ u
    exact ⟨χ,branch_eval p q χ⟩

def Step (p q : P) :=
  (∀ t, Admits q t → Admits p t) ∧ ∃ t, Admits p t ∧ ¬ Admits q t

theorem Step.left {p q : P} (h : Step p q) {r : P} {v : T} (other : Admits r v) :
    Step (branch p r) (branch q r) := by
  constructor
  · intro t ht
    obtain ⟨x,y,eq,hx,hy⟩ := branch_iff.mp ht
    exact branch_iff.mpr ⟨x,y,eq,h.1 x hx,hy⟩
  · obtain ⟨x,hx,miss⟩ := h.2
    refine ⟨fork x v,branch_iff.mpr ⟨x,v,rfl,hx,other⟩,?_⟩
    intro bad
    obtain ⟨y,z,eq,hy,_⟩ := branch_iff.mp bad
    exact miss ((fork_inj eq).1.symm ▸ hy)

theorem Step.right {p q : P} (h : Step p q) {r : P} {v : T} (other : Admits r v) :
    Step (branch r p) (branch r q) := by
  constructor
  · intro t ht
    obtain ⟨x,y,eq,hx,hy⟩ := branch_iff.mp ht
    exact branch_iff.mpr ⟨x,y,eq,hx,h.1 y hy⟩
  · obtain ⟨x,hx,miss⟩ := h.2
    refine ⟨fork v x,branch_iff.mpr ⟨v,x,rfl,other,hx⟩,?_⟩
    intro bad
    obtain ⟨y,z,eq,_,hz⟩ := branch_iff.mp bad
    exact miss ((fork_inj eq).2.symm ▸ hz)

theorem Step.strict {p q : P} (h : Step p q) :
    Strict (fun _ : Unit => p) (fun _ : Unit => q) := by
  constructor
  · rintro r ⟨θ,ok⟩
    obtain ⟨φ,hit⟩ := h.1 _ ⟨θ,(ok ()).symm⟩
    exact ⟨φ,fun i => by cases i; exact hit.symm⟩
  · intro back
    obtain ⟨t,⟨θ,yes⟩,miss⟩ := h.2
    obtain ⟨φ,ok⟩ := back (fun _ => t) ⟨θ,fun _ => yes.symm⟩
    exact miss ⟨φ,(ok ()).symm⟩

/-- The budget k is spent first at the root, then in the left subtree,
    then in the right. Prefixing each path by the branch bit keeps the
    two families of remaining holes disjoint. -/
def expose : Nat → Nat → P
  | _,0 => .hole []
  | 0,_+1 => Pattern.lift leaf
  | n+1,k+1 => branch (expose n k) (expose n (k - (full n).nodes))

theorem retained (n k : Nat) : Admits (expose n k) (full n) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => exact ⟨fun _ => leaf,rfl⟩
    | succ => exact ⟨fun _ => leaf,Pattern.eval_lift ..⟩
  | succ n ih =>
    cases k with
    | zero => exact ⟨fun _ => full (n+1),rfl⟩
    | succ => exact branch_iff.mpr ⟨_,_,rfl,ih _,ih _⟩

theorem saturated (n k : Nat) (h : (full n).nodes ≤ k) :
    expose n k = expose n (full n).nodes := by
  induction n generalizing k with
  | zero =>
    change 1 ≤ k at h
    cases k
    · omega
    · rfl
  | succ n ih =>
    rw [full,fork_nodes] at h ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [expose,expose,ih k (by omega),ih (k - _) (by omega),
        ih ((full n).nodes + _) (by omega),
        show (full n).nodes + (full n).nodes - (full n).nodes = (full n).nodes by omega]

theorem step (n k : Nat) (less : k < (full n).nodes) :
    Step (expose n k) (expose n (k+1)) := by
  induction n generalizing k with
  | zero =>
    have eq : k = 0 := by change k < 1 at less; omega
    subst k
    refine ⟨fun t _ => ⟨fun _ => t,rfl⟩,fork leaf leaf,⟨fun _ => fork leaf leaf,rfl⟩,?_⟩
    rintro ⟨θ,h⟩
    rw [expose,Pattern.eval_lift] at h
    cases h
  | succ n ih =>
    rw [full,fork_nodes] at less
    cases k with
    | zero =>
      refine ⟨fun t _ => ⟨fun _ => t,rfl⟩,leaf,⟨fun _ => leaf,rfl⟩,?_⟩
      intro bad
      obtain ⟨x,y,h,_⟩ := branch_iff.mp bad
      cases h
    | succ k =>
      rw [expose,expose]
      by_cases lt : k < (full n).nodes
      · rw [show k - (full n).nodes = 0 by omega,
          show k+1 - (full n).nodes = 0 by omega]
        exact (ih k lt).left (retained _ _)
      · rw [saturated n k (by omega),saturated n (k+1) (by omega),
          show k+1 - (full n).nodes = k - (full n).nodes + 1 by omega]
        exact (ih _ (by omega)).right (retained _ _)

end JCA.Thesis.Sharp

namespace JCA.Thesis.Sharp
open Tuples

def shared : Nat → Constraint rank Nat
  | 0 => [⟨.hole 0,Pattern.lift leaf⟩]
  | n+1 =>
    ⟨.hole (n+1),.node true (two (.hole n) (.hole n))⟩ :: shared n

theorem shared_length (n : Nat) : (shared n).length = n+1 := by
  induction n <;> simp_all [shared]

theorem solves (n : Nat) : Holds (shared n) full := by
  induction n with
  | zero =>
    intro e mem
    obtain rfl := List.mem_singleton.mp mem
    exact (Pattern.eval_lift ..).symm
  | succ n ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact (node_eval (.hole n) (.hole n) full).symm
    · exact ih _ h

theorem forced {n : Nat} {θ : Nat → T} (h : Holds (shared n) θ) :
    θ n = full n := by
  induction n with
  | zero => exact (h _ (List.mem_cons_self ..)).trans (Pattern.eval_lift ..)
  | succ n ih =>
    have prev := ih (fun e he => h e (List.mem_cons.mpr (.inr he)))
    have last := h _ (List.mem_cons_self ..)
    change θ (n+1) = (Pattern.node true (two (.hole n) (.hole n))).eval θ at last
    rw [last,node_eval,Pattern.eval,prev,full]

/-- n+1 short equations force the common target of a chain of exactly
    2^(n+1)-1 strict refinements. -/
theorem sharp (n : Nat) :
    (shared n).length = n+1 ∧ Holds (shared n) full ∧
    (∀ θ, Holds (shared n) θ → θ n = full n) ∧
    (∀ k, Instance (fun _ : Unit => expose n k) (fun _ => full n)) ∧
    (∀ k, k < 2^(n+1)-1 →
      Strict (fun _ : Unit => expose n k) (fun _ : Unit => expose n (k+1))) := by
  refine ⟨shared_length n,solves n,fun _ => forced,?_,?_⟩
  · intro k
    obtain ⟨θ,h⟩ := retained n k
    exact ⟨θ,fun _ => h.symm⟩
  · intro k h
    have := unfolded n
    exact (step n k (by omega)).strict

end JCA.Thesis.Sharp
