import JCA.Maximal.Several
import JCA.Branching.Padding

namespace JCA.Maximal.Single
open Pattern Branching

/- One premise y = f(a,x) and one conclusion z = a. All remaining
   children of f are a, so the signature may have any arity ≥ 2. -/

variable {S X : Type} {r : S → Nat} (kit : Padding r)

def a := kit.alphabet.base
def f (x y : Tree r) : Tree r :=
  .node kit.f (fun i => if i.val = 0 then x else if i.val = 1 then y else a kit)

theorem inject {x y u v : Tree r} (e : f kit x y = f kit u v) : x = u ∧ y = v := by
  have eq := eq_of_heq (Tree.node.inj e).2
  exact ⟨congrFun eq kit.first,congrFun eq kit.second⟩

theorem different : f kit (a kit) (a kit) ≠ a kit :=
  fun e => kit.alphabet.diff (Tree.node.inj e).1.symm

@[simp] theorem eval_null (θ : X → Tree r) : (kit.null).eval θ = a kit := by
  rw [Padding.null,eval]
  unfold a Padding.alphabet
  congr 1
  funext i
  exact (kit.zeroElim i).elim

@[simp] theorem eval_pair (θ : X → Tree r) (x y : Pattern r X) :
    (kit.pair x y).eval θ = f kit (x.eval θ) (y.eval θ) := by
  rw [Padding.pair,eval,f]
  congr 1
  funext i
  split
  · rfl
  · split
    · rfl
    · exact eval_null ..

def U (_ : Fin 3) := False
instance : DecidablePred U := fun _ => isFalse id

def D (_ : Unit) : Constraint r (Fin 3) := [⟨hole 1,kit.pair kit.null (hole 0)⟩]
def C (_ : Unit) : Constraint r (Fin 3) := [⟨hole 2,kit.null⟩]

@[simp] theorem premise (g : Fin 3 → Tree r) :
    Holds (D kit ()) g ↔ g 1 = f kit (a kit) (g 0) := by simp [Holds,D,eval]

@[simp] theorem conclusion (g : Fin 3 → Tree r) :
    Holds (C kit ()) g ↔ g 2 = a kit := by simp [Holds,C,eval]

def chain : Nat → Pattern r X → Pattern r X
  | 0, p => p
  | m+1, p => kit.pair kit.null (chain m p)

def pad : Nat → Tree r → Tree r
  | 0, p => p
  | m+1, p => f kit (a kit) (pad m p)

@[simp] theorem eval_chain (m) (p : Pattern r X) (θ : X → Tree r) :
    (chain kit m p).eval θ = pad kit m (p.eval θ) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [chain,eval_pair,eval_null,ih,pad]

theorem cancel (m) {x y : Tree r} (h : pad kit m x = pad kit m y) : x = y := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (inject kit h).2

/-- x = F^m(a), y = f(a,F^m(z)), where F(t) = f(a,t). -/
def Q (m : Nat) : Tuple r 3 Unit :=
  fun i => if i.val = 0 then chain kit m kit.null else if i.val = 1 then
    kit.pair kit.null (chain kit m (hole ())) else hole ()

theorem row (m) (θ : Unit → Tree r) :
    Holds (D kit ()) (fun i => (Q kit m i).eval θ) ↔ θ () = a kit := by
  rw [premise]
  change (kit.pair kit.null (chain kit m (hole ()))).eval θ =
    f kit (a kit) ((chain kit m kit.null).eval θ) ↔ _
  rw [eval_pair,eval_null,eval_chain,eval_chain,eval_null,eval]
  exact ⟨fun h => cancel kit m (inject kit h).2,fun h => by rw [h]⟩

theorem valid (m) : Admissible U (D kit) (C kit) (inst (Q kit m)) := by
  refine (admissible_iff kit.alphabet _).mpr ⟨fun _ h => h.elim,?_⟩
  rintro ⟨⟩
  constructor
  · exact ⟨_,⟨fun _ => a kit,fun _ => rfl⟩,(row ..).mpr rfl⟩
  · rintro g ⟨θ,e⟩ h
    rw [funext e] at h
    rw [conclusion,e]
    exact (row ..).mp h

theorem uniform (m) : Uniform.Accepted U (D kit) (C kit) (inst (Q kit m)) := by
  refine (Uniform.criterion _ kit.alphabet).mpr ⟨valid kit m,?_⟩
  rintro ⟨⟩ _
  refine ⟨fun _ => a kit,?_,(row ..).mpr rfl⟩
  rintro ⟨⟩ h
  exact (h.2 ⟨2,rfl⟩).elim

end JCA.Maximal.Single
