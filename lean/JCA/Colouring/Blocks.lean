import JCA.Colouring.ThreeProof

/- Two early generators suffice. Think of f(t,a) as a blank token,
   and f(t,f(a,a)) as a marked token. The first generator gives a
   single blank. The second gives the list 1101000 ending at a. -/
namespace JCA.Colouring.Two
open Pattern
variable {S X : Type} {rank : S → Nat} (K : Kit rank)

def cell (t b q : Tree rank) := K.fork (K.fork t b) q

/-- Repeated positions in the test word copy x, y and z. Its central
    token is always marked. The final q is an output of the strategy. -/
def row {A : Type} (cons : A → A → A) (x y z hot q : A) :=
  cons x (cons x (cons y (cons hot (cons z (cons y (cons z q))))))

def word (t x y z q : Tree rank) := row (cell K t) x y z K.two q
def blank (t : Tree rank) := K.fork t K.atom
def block (t : Tree rank) := word K t K.two K.atom K.atom K.atom

def cellTerm (t b q : Pattern rank X) := K.pair (K.pair t b) q
def write (t x y z q : Pattern rank X) := row (cellTerm K t) x y z (lift K.two) q
def blankTerm (t : Pattern rank X) := K.pair t (lift K.atom)
def blockTerm (t : Pattern rank X) := write K t (lift K.two) (lift K.atom) (lift K.atom) (lift K.atom)

@[simp] theorem eval_write (t x y z q : Pattern rank X) (θ : X → Tree rank) :
    (write K t x y z q).eval θ =
      word K (t.eval θ) (x.eval θ) (y.eval θ) (z.eval θ) (q.eval θ) := by
  simp [write,word,row,cellTerm,cell]

@[simp] theorem eval_blank (t : Pattern rank X) (θ : X → Tree rank) :
    (blankTerm K t).eval θ = blank K (t.eval θ) := by simp [blankTerm,blank]

@[simp] theorem eval_block (t : Pattern rank X) (θ : X → Tree rank) :
    (blockTerm K t).eval θ = block K (t.eval θ) := by simp [blockTerm,block]

theorem cell_inj {t x y v w : Tree rank} (eq : cell K t x v = cell K t y w) :
    x = y ∧ v = w :=
  ⟨(K.inj (K.inj eq).1).2,(K.inj eq).2⟩

def Uses (θ : Tree rank → X → Tree rank) (p : Pattern rank X) :=
  ∀ i, occurs i p → (∀ t, θ t i = blank K t) ∨ (∀ t, θ t i = block K t)

variable {θ : Tree rank → X → Tree rank} {p : Pattern rank X}

theorem no_projection (ok : Uses K θ p) : ¬ ∀ t, p.eval (θ t) = t := by
  intro all
  cases p with
  | hole i =>
    rcases ok i rfl with eq | eq
    · exact K.fork_ne _ _ ((eq _).symm.trans (all K.atom))
    · exact K.fork_ne _ _ ((eq _).symm.trans (all K.atom))
  | node g args =>
    obtain ⟨t,ne⟩ := K.alphabet.avoid g
    exact ne _ (all t).symm

theorem decompose {a b : Tree rank → Tree rank} (ok : Uses K θ p)
    (eq : ∀ t, p.eval (θ t) = K.fork (a t) (b t)) :
    (∀ t, K.fork (a t) (b t) = blank K t) ∨
    (∀ t, K.fork (a t) (b t) = block K t) ∨
    (∃ l r, Uses K θ l ∧ Uses K θ r ∧ ∀ t, l.eval (θ t) = a t ∧ r.eval (θ t) = b t) := by
  cases p with
  | hole i =>
    rcases ok i rfl with left | right
    · exact .inl (fun t => (eq t).symm.trans (left t))
    · exact .inr (.inl (fun t => (eq t).symm.trans (right t)))
  | node g args =>
    have head := (Tree.node.inj (eq K.atom)).1
    subst g
    refine .inr (.inr ⟨args K.fst,args K.snd,fun i h => ok i ⟨K.fst,h⟩,
      fun i h => ok i ⟨K.snd,h⟩,?_⟩)
    intro t
    have children := eq_of_heq (Tree.node.inj (eq t)).2
    exact ⟨congrFun children K.fst,congrFun children K.snd⟩

/-- If a term can make one token uniformly, that token is blank.
    The whole block has a pair as its left child already at t = a. -/
theorem only_blank {a : Tree rank → Tree rank} (ok : Uses K θ p)
    (eq : ∀ t, p.eval (θ t) = K.fork t (a t)) : a K.atom = K.atom := by
  rcases decompose K (a := id) (b := a) ok eq with low | high | ⟨_,_,left,_,both⟩
  · exact (K.inj (low _)).2
  · exact (K.atom_ne _ _ (K.inj (high K.atom)).1).elim
  · exact (no_projection K left (fun t => (both t).1)).elim

/-- Reading a nonempty list at a cell either copies the block or
    builds a blank and leaves the rest to another scoped subterm. -/
theorem peel {a b : Tree rank → Tree rank} (ok : Uses K θ p)
    (eq : ∀ t, p.eval (θ t) = cell K t (a t) (b t)) :
    cell K K.atom (a K.atom) (b K.atom) = block K K.atom ∨
    (a K.atom = K.atom ∧ ∃ q, Uses K θ q ∧ ∀ t, q.eval (θ t) = b t) := by
  rcases decompose K (a := fun t => K.fork t (a t)) (b := b) ok eq with
    low | high | ⟨l,r,left,right,both⟩
  · exact (K.fork_ne _ _ (K.inj (low K.atom)).1).elim
  · exact .inl (high K.atom)
  · exact .inr ⟨only_blank K (a := a) left (fun t => (both t).1),r,right,fun t => (both t).2⟩

end JCA.Colouring.Two
