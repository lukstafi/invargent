import JCA.BinaryCode.Syntax
import JCA.BinaryCode.Coiter

namespace JCA.BinaryCode
open RationalReplay

variable {Q : Type}

/-- Every port pairs an atom with a wrapper. Their left spines have
    lengths zero and two, regardless of the wrapper's payload. -/
def Safe (l r : Q → B) :=
  ∀ q, (l q = bin.atom ∧ ∃ k t, r q = bin.layer k t) ∨
    (r q = bin.atom ∧ ∃ k t, l q = bin.layer k t)

namespace Parse

variable {l r : Q → B} {a b c d x y : B}

theorem fork_inj (h : bin.fork a b = bin.fork c d) : a = c ∧ b = d := by
  have eq := eq_of_heq (Rational.Tree.node.inj h).2
  exact ⟨congrFun eq ⟨0,by decide⟩,congrFun eq ⟨1,by decide⟩⟩

theorem atom_ne (a b : B) : bin.atom ≠ bin.fork a b := by
  intro h
  cases (Rational.Tree.node.inj h).1

theorem fork_desc (a b : B) : Desc a (bin.fork a b) ∧ Desc b (bin.fork a b) := by
  let args : Fin (bit true) → B := fun i => if i.val = 0 then a else b
  exact ⟨Desc.child true args ⟨0,by decide⟩,Desc.child true args ⟨1,by decide⟩⟩

theorem reverse (h : Generated l r x y) : Generated r l y x := by
  refine ⟨fun u v => Generated l r v u,h,?_⟩
  intro u v e
  rcases e.cases with ⟨q,f,g⟩ | ⟨s,xs,ys,f,g,ok⟩
  · exact .inl ⟨q,g,f⟩
  · exact .inr ⟨s,ys,xs,g,f,ok⟩

theorem fork_eta (args : Fin (bit true) → B) :
    Rational.Tree.node true args = bin.fork (args ⟨0,by decide⟩) (args ⟨1,by decide⟩) := by
  apply congrArg (Rational.Tree.node (rank := bit) true)
  funext i
  rcases Binary.Signature.two i with rfl | rfl <;> rfl

/-- A fork can disappear only when an entire wrapper is exchanged
    for an atom at a port. -/
theorem fork_cases (ok : Safe l r) (h : Generated l r (bin.fork a b) y) :
    (∃ k t, bin.fork a b = bin.layer k t ∧ y = bin.atom) ∨
      ∃ c d, y = bin.fork c d ∧ Generated l r a c ∧ Generated l r b d := by
  rcases h.cases with ⟨q,f,g⟩ | ⟨s,xs,ys,f,g,each⟩
  · rcases ok q with ⟨e,_⟩ | ⟨e,k,t,w⟩
    · exact (atom_ne _ _ (f.trans e).symm).elim
    · exact .inl ⟨k,t,f.trans w,g.trans e⟩
  · have tag : true = s := (Rational.Tree.node.inj f).1
    subst s
    rw [fork_eta] at f g
    obtain ⟨rfl,rfl⟩ := fork_inj f
    exact .inr ⟨_,_,g,each _,each _⟩

/-- A finite, even number of left edges leads to an atom. A tree
    with an infinite left spine has no proof of this predicate. -/
inductive Even : B → Prop where
  | atom : Even bin.atom
  | step {x : B} (y z : B) : Even x → Even (bin.fork (bin.fork x y) z)

theorem even_fork (h : Even (bin.fork a b)) :
    ∃ x y, a = bin.fork x y ∧ Even x := by
  generalize he : bin.fork a b = t at h
  cases h with
  | atom => exact (atom_ne _ _ he.symm).elim
  | step _ _ hx => exact ⟨_,_,(fork_inj he).1,hx⟩

theorem odd (h : Even a) : ¬ Even (bin.fork a b) := by
  induction h generalizing b with
  | atom =>
    intro bad
    obtain ⟨_,_,eq,_⟩ := even_fork bad
    exact atom_ne _ _ eq
  | step _ _ _ ih =>
    intro bad
    obtain ⟨_,_,eq,h⟩ := even_fork bad
    rw [← (fork_inj eq).1] at h
    exact ih h

theorem no_layer (h : Even a) (k : Nat) (t : B) : bin.fork a b ≠ bin.layer k t := by
  intro eq
  have e := (fork_inj eq).1
  rw [e] at h
  exact odd .atom h

theorem pass (ok : Safe l r) (h : Generated l r (bin.fork a b) y)
    (clean : ∀ k t, bin.fork a b ≠ bin.layer k t) :
    ∃ c d, y = bin.fork c d ∧ Generated l r a c ∧ Generated l r b d := by
  rcases fork_cases ok h with ⟨k,t,e,_⟩ | result
  · exact (clean k t e).elim
  · exact result

theorem even_sync (ok : Safe l r) (h : Generated l r x y) (even : Even x) : Even y := by
  induction even generalizing y with
  | atom =>
    rcases h.cases with ⟨q,_,hy⟩ | ⟨s,xs,ys,e,rfl,_⟩
    · rw [hy]
      rcases ok q with ⟨_,k,t,eq⟩ | ⟨eq,_⟩
      · rw [eq]; exact .step _ _ .atom
      · rw [eq]; exact .atom
    · have tag : false = s := (Rational.Tree.node.inj e).1
      subst s
      have eq : Rational.Tree.node false ys = bin.atom := by
        apply congrArg (Rational.Tree.node (rank := bit) false)
        funext i; exact nomatch i
      rw [eq]; exact .atom
  | step _ _ ha ih =>
    rcases fork_cases ok h with ⟨_,_,_,rfl⟩ | ⟨c,d,rfl,hc,_⟩
    · exact .atom
    · obtain ⟨u,v,rfl,hu,_⟩ := pass ok hc (no_layer ha)
      exact .step _ _ (ih hu)

end Parse

theorem Safe.swap {l r : Q → B} (h : Safe l r) : Safe r l := fun q => (h q).symm

end JCA.BinaryCode
