import JCA.Certificate.Written

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat}

/-- An input points to an original, unexpanded term. If its head is a
    variable, follow all aliases to the current unbound representative. -/
def Ready (σ : Bodies rank n) (p : Term rank n) :=
  ∀ i, p = .hole i → σ i = .hole i

structure Pointers (σ h : Bodies rank n) : Prop where
  reads : ∀ x, (h x).sub σ = σ x
  ready : ∀ x, Ready σ (h x)

def root (h : Bodies rank n) : Term rank n → Term rank n
  | .hole i => h i
  | .node g args => .node g args

def Follows (f : Term rank n → Term rank n) (θ : Inputs rank n) (h : Bodies rank n) :=
  ∀ x, θ x = (f (h x)).eval θ

/-- Only the exposed original constructors are constrained. -/
structure Preserves (M : List (Term rank n)) (f : Term rank n → Term rank n) : Prop where
  hole : ∀ x, f (.hole x) = .hole x
  node : ∀ {g : S} {args : Fin (rank g) → Term rank n}, node g args ∈ M →
    f (node g args) = node g (fun i => f (args i))

theorem Preserves.smaller {M N : List (Term rank n)} {f : Term rank n → Term rank n}
    (h : Preserves N f) (sub : ∀ t ∈ M, t ∈ N) : Preserves M f :=
  ⟨h.hole,fun mem => h.node (sub _ mem)⟩

namespace Pointers
variable {σ h : Bodies rank n} (p : Pointers σ h)

theorem initial : Pointers (rank := rank) (n := n) hole hole where
  reads _ := rfl
  ready _ _ _ := rfl

include p

theorem root_reads (t : Term rank n) : (root h t).sub σ = t.sub σ := by
  cases t with
  | hole x => exact p.reads x
  | node => rfl

theorem root_ready (t : Term rank n) : Ready σ (root h t) := by
  cases t with
  | hole x => exact p.ready x
  | node => intro i eq; cases eq

theorem root_hole {t : Term rank n} {x : Fin n} (atVar : t.sub σ = .hole x) :
    root h t = .hole x := by
  have eq := (p.root_reads t).trans atVar
  have ok := p.root_ready t
  cases w : root h t with
  | node => rw [w,sub] at eq; contradiction
  | hole y =>
    rw [w,sub,ok y w] at eq
    exact eq

theorem root_node {t : Term rank n} {g : S} {xs : Fin (rank g) → Term rank n}
    (atNode : t.sub σ = node g xs) :
    ∃ args, root h t = node g args ∧ ∀ i, (args i).sub σ = xs i := by
  have eq := (p.root_reads t).trans atNode
  have ok := p.root_ready t
  cases w : root h t with
  | hole y => rw [w,sub,ok y w] at eq; contradiction
  | node f args =>
    rw [w,sub] at eq
    have same := (Pattern.node.inj eq).1
    subst f
    exact ⟨_,rfl,fun i => congrFun (eq_of_heq (Pattern.node.inj eq).2) i⟩

omit p in
theorem root_eval {M : List (Term rank n)} {f : Term rank n → Term rank n}
    (kept : Preserves M f) {θ : Inputs rank n} (follow : Follows f θ h) (t : Term rank n) :
    (f t).eval θ = (f (root h t)).eval θ := by
  cases t with
  | node => rfl
  | hole i => rw [kept.hole,eval]; exact follow i

end Pointers

/-- Updating an alias changes just the pointers that name that alias.
    Unexpanded constructors need no edits. -/
noncomputable def redirect (h : Bodies rank n) (x : Fin n) (t : Term rank n) : Bodies rank n := by
  classical
  exact fun i => if h i = .hole x then t else h i

variable {σ h : Bodies rank n} {a : Pivot rank (Fin n)} {t : Term rank n}

theorem advance (p : Pointers σ h) (ready : Ready σ t) (read : t.sub σ = a.term)
    (absent : ¬ occurs a.var a.term) :
    Pointers (fun i => (σ i).sub a.bind) (redirect h a.var t) := by
  have still (u : Term rank n) (ok : Ready σ u) (ne : u ≠ .hole a.var) :
      Ready (fun i => (σ i).sub a.bind) u := by
    intro j eq
    have dj : j ≠ a.var := by rintro rfl; exact ne eq
    dsimp only
    rw [ok j eq,sub,Pivot.bind,if_neg dj]
  constructor
  · intro i
    unfold redirect
    split
    · rename_i eq
      have alias := p.ready i _ eq
      have si := p.reads i
      rw [eq,sub,alias] at si
      rw [← sub_sub,read,← si,sub,Pivot.bind,if_pos rfl]
      refine (congr_sub a.term (τ := hole) ?_).trans (sub_id _)
      intro x hx
      have ne : x ≠ a.var := fun e => absent (e ▸ hx)
      exact if_neg ne
    · rw [← sub_sub,p.reads]
  · intro i
    unfold redirect
    split
    · apply still t ready
      intro eq
      rw [eq,sub,ready _ eq] at read
      exact absent (by rw [← read]; exact rfl)
    · exact still _ (p.ready i) (by assumption)

theorem redirect_follows {f : Term rank n → Term rank n} {θ : Inputs rank n}
    {M : List (Term rank n)} (kept : Preserves M f) (follow : Follows f θ h)
    {x : Fin n} (force : θ x = (f t).eval θ) : Follows f θ (redirect h x t) := by
  intro i
  rw [follow i]
  unfold redirect
  split
  · rename_i eq
    rw [eq,kept.hole,eval,force]
  · rfl

end JCA.Certificate

namespace JCA.Certificate
open Pattern
variable {S : Type} {rank : S → Nat} {n : Nat}
    {σ h : Bodies rank n} {p q u : Term rank n} {path : List Nat} {x : Fin n}

/-- A walk in an eagerly substituted equation needs at most two raw
    constructors per descent, irrespective of the lengths of alias
    chains. The raw endpoint becomes the pointer for the new binding. -/
theorem inspect (ptr : Pointers σ h) (w : Walk p q path x u)
    {l r : Term rank n} (left : l.sub σ = p) (right : r.sub σ = q) :
    ∃ (M : List (Term rank n)) (t : Term rank n),
      M.length ≤ 2 * path.length ∧ Ready σ t ∧ t.sub σ = u ∧
      ∀ f θ, Preserves M f → Follows f θ h →
        (f l).eval θ = (f r).eval θ → θ x = (f t).eval θ := by
  induction w generalizing l r with
  | left x u =>
    refine ⟨[],root h r,Nat.zero_le _,ptr.root_ready _,(ptr.root_reads _).trans right,?_⟩
    intro f θ kept follow eq
    rw [Pointers.root_eval kept follow l,ptr.root_hole left,kept.hole,eval] at eq
    exact eq.trans (Pointers.root_eval kept follow r)
  | right x u =>
    refine ⟨[],root h l,Nat.zero_le _,ptr.root_ready _,(ptr.root_reads _).trans left,?_⟩
    intro f θ kept follow eq
    rw [Pointers.root_eval kept follow r,ptr.root_hole right,kept.hole,eval] at eq
    exact eq.symm.trans (Pointers.root_eval kept follow l)
  | @down g xs ys i ds x u next ih =>
    obtain ⟨a,ea,va⟩ := ptr.root_node left
    obtain ⟨b,eb,vb⟩ := ptr.root_node right
    obtain ⟨M,t,len,ok,eq,force⟩ := ih (va i) (vb i)
    refine ⟨node g a :: node g b :: M,t,by simp only [List.length_cons]; omega,ok,eq,?_⟩
    intro f θ kept follow same
    have small : Preserves M f := kept.smaller (fun _ mem => .tail _ (.tail _ mem))
    apply force f θ small follow
    rw [Pointers.root_eval kept follow l,Pointers.root_eval kept follow r,ea,eb,
      kept.node (.head _), kept.node (.tail _ (.head _))] at same
    exact congrFun (eq_of_heq (Tree.node.inj same).2) i

end JCA.Certificate
