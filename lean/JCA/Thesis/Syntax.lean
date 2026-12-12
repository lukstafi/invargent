import Std

/- Chapter 4, Theorem 4.5R. A constructor has type children and a separate
   list of arguments in side sorts. A maximal side expression is opaque
   except to the solver of its own sort. -/
namespace JCA.Thesis

variable {S K : Type}

structure Signature (S K : Type) where
  rank : K → Nat
  arity : K → Nat
  sort : (k : K) → Fin (arity k) → S

abbrev Family (A B : S → Type) := (s : S) → A s → B s

inductive Ty (F : Signature S K) (V : S → Type) where
  | node (k : K) (idx : (j : Fin (F.arity k)) → V (F.sort k j))
    (args : Fin (F.rank k) → Ty F V)

inductive Term (F : Signature S K) (E : S → Type) (H : Type) where
  | hole (h : H)
  | node (k : K) (idx : (j : Fin (F.arity k)) → E (F.sort k j))
    (args : Fin (F.rank k) → Term F E H)

variable {F : Signature S K} {E V W : S → Type} {H X : Type}

def Ty.root : Ty F V → K
  | .node k _ _ => k

def Ty.Diverse (F : Signature S K) (V : S → Type) :=
  ∃ a b : Ty F V, a.root ≠ b.root

theorem Ty.Diverse.other (many : Ty.Diverse F V) (k : K) :
    ∃ t : Ty F V, t.root ≠ k := by
  obtain ⟨a,b,h⟩ := many
  by_cases eq : a.root = k
  · exact ⟨b, fun e => h (eq.trans e.symm)⟩
  · exact ⟨a,eq⟩

namespace Term

def eval (ρ : Family E V) (θ : H → Ty F V) : Term F E H → Ty F V
  | .hole h => θ h
  | .node k idx args =>
    .node k (fun j => ρ _ (idx j)) (fun j => eval ρ θ (args j))

def Occurs (h : H) : Term F E H → Prop
  | .hole g => h = g
  | .node _ _ args => ∃ j, Occurs h (args j)

/-- A proof-relevant address. Two identical occurrences in distinct
    argument positions give different addresses. -/
inductive Leaf (s : S) (e : E s) : Term F E H → Type where
  | here {k idx args} (j : Fin (F.arity k)) (hs : F.sort k j = s)
    (he : hs ▸ idx j = e) : Leaf s e (.node k idx args)
  | child {k idx args} (i : Fin (F.rank k)) (atChild : Leaf s e (args i)) :
    Leaf s e (.node k idx args)

variable {t : Term F E H} {ρ σ : Family E V} {θ φ : H → Ty F V}

theorem recover_hole {h : H} (atHole : t.Occurs h)
    (same : t.eval ρ θ = t.eval σ φ) : θ h = φ h := by
  induction t with
  | hole g => cases (show h = g from atHole); exact same
  | node k idx args ih =>
    obtain ⟨j, hj⟩ := atHole
    have eq := (Ty.node.inj same).2.2
    exact ih j hj (congrFun (eq_of_heq eq) j)

theorem recover_leaf {s : S} {e : E s} (atLeaf : Leaf s e t)
    (same : t.eval ρ θ = t.eval σ φ) : ρ s e = σ s e := by
  induction t with
  | hole => cases atLeaf
  | node k idx args ih =>
    obtain ⟨_,i,a⟩ := Ty.node.inj same
    cases atLeaf with
    | here j hs he =>
      subst s
      subst e
      exact congrFun (eq_of_heq i) j
    | child j sub => exact ih j sub (congrFun (eq_of_heq a) j)

theorem eval_congr (holes : ∀ h, t.Occurs h → θ h = φ h)
    (leaves : ∀ s e, Leaf s e t → ρ s e = σ s e) : t.eval ρ θ = t.eval σ φ := by
  induction t with
  | hole g => exact holes g rfl
  | node k idx args ih =>
    unfold eval
    congr 1
    · funext j; exact leaves _ (idx j) (.here j rfl rfl)
    · funext i
      exact ih i (fun h ho => holes h ⟨i,ho⟩)
        (fun s e path => leaves s e (.child i path))

/-- Simultaneous substitution. A name inside a replacement retains
    its old meaning. -/
def subst (σ : Family E W) (τ : H → Term F W X) : Term F E H → Term F W X
  | .hole h => τ h
  | .node k idx args =>
    .node k (fun j => σ _ (idx j)) (fun i => subst σ τ (args i))

theorem eval_subst (σ : Family E W) (τ : H → Term F W X)
    (r : Family W V) (z : X → Ty F V) (p : Term F E H) :
    (p.subst σ τ).eval r z =
      p.eval (fun s e => r s (σ s e)) (fun h => (τ h).eval r z) := by
  induction p <;> simp_all [subst,eval]

end Term
end JCA.Thesis
