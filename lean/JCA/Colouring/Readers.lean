import JCA.Colouring.Palette

/- Reading inputs of the form f(labelⱼ,t). An open term evaluated
   at those inputs cannot project out the final coordinate t. -/
namespace JCA.Colouring.Kit
open Pattern
variable {S X E J : Type} {rank : S → Nat} (K : Kit rank)

def raw (j : Fin 6) := K.fork (K.colour (arc j).1) (K.colour (arc j).2)
def input (j : Fin 6) (t : Tree rank) := K.fork (K.raw j) t

def Reads (labels : J → Tree rank) (θ : Tree rank → X → Tree rank) (p : Pattern rank X) :=
  ∀ i, occurs i p → ∃ j, ∀ t, θ t i = K.fork (labels j) t

variable {labels : J → Tree rank} {θ : Tree rank → X → Tree rank} {p : Pattern rank X}

theorem no_projection (ok : K.Reads labels θ p) : ¬ ∀ t, p.eval (θ t) = t := by
  intro all
  cases p with
  | hole i =>
    obtain ⟨j,eq⟩ := ok i rfl
    exact K.fork_ne _ _ ((eq _).symm.trans (all K.atom))
  | node g args =>
    obtain ⟨t,ne⟩ := K.alphabet.avoid g
    exact ne _ (all t).symm

/-- A root matching a pair uniformly must be an input or expose two
    subterms, each still restricted to the same inputs. -/
theorem decompose {a b : Tree rank → Tree rank} (ok : K.Reads labels θ p)
    (eq : ∀ t, p.eval (θ t) = K.fork (a t) (b t)) :
    (∃ j, ∀ t, a t = labels j ∧ b t = t) ∨
    (∃ l r, K.Reads labels θ l ∧ K.Reads labels θ r ∧ ∀ t, l.eval (θ t) = a t ∧ r.eval (θ t) = b t) := by
  cases p with
  | hole i =>
    obtain ⟨j,value⟩ := ok i rfl
    exact .inl ⟨j,fun t => K.inj ((eq t).symm.trans (value t))⟩
  | node g args =>
    have head := (Tree.node.inj (eq K.atom)).1
    subst g
    refine .inr ⟨args K.fst,args K.snd,fun i h => ok i ⟨K.fst,h⟩,
      fun i h => ok i ⟨K.snd,h⟩,?_⟩
    intro t
    have children := eq_of_heq (Tree.node.inj (eq t)).2
    exact ⟨congrFun children K.fst,congrFun children K.snd⟩

theorem whole_input {a : Tree rank → Tree rank} (ok : K.Reads labels θ p)
    (eq : ∀ t, p.eval (θ t) = K.fork (a t) t) : ∃ j, ∀ t, a t = labels j := by
  rcases K.decompose (a := a) (b := id) ok eq with ⟨j,head⟩ | ⟨_,_,_,tail,both⟩
  · exact ⟨j,fun t => (head t).1⟩
  · exact (K.no_projection tail (fun t => (both t).2)).elim

def output (a : E → Tree rank → Tree rank) (edges : List E) (t : Tree rank) :=
  K.seq (edges.map (fun e => K.fork (a e t) t))

theorem no_tail (a : E → Tree rank → Tree rank) (edges : List E) :
    ¬ ∀ t, K.output a edges t = t := by
  intro eq
  cases edges with
  | nil => exact K.atom_ne _ _ (eq K.two)
  | cons => exact K.fork_ne _ _ (eq K.atom)

/-- Each position in a uniformly correct output chooses one fixed
    label, even if the proposed entries depend on t. -/
theorem rigid {a : E → Tree rank → Tree rank} {edges : List E} (ok : K.Reads labels θ p)
    (eq : ∀ t, p.eval (θ t) = K.output a edges t) :
    ∀ e ∈ edges, ∃ j, ∀ t, a e t = labels j := by
  induction edges generalizing p with
  | nil => simp
  | cons e edges ih =>
    rcases K.decompose (a := fun t => K.fork (a e t) t)
      (b := K.output a edges) ok eq with ⟨_,bad⟩ | ⟨l,r,head,tail,both⟩
    · exact (K.no_tail a edges (fun t => (bad t).2)).elim
    intro i mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact K.whole_input head (fun t => (both t).1)
    · exact ih tail (fun t => (both t).2) _ later

end JCA.Colouring.Kit
