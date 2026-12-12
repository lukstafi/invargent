import JCA.Maximal.Binary

namespace JCA.Maximal.Example.Ladder
open Pattern

/- The two-branch infinite family from round 43. X ends in the fork
   f(q,q). Y's right argument ends in f(s,p). The premise compares
   them after stripping exactly m pairs of independent padding leaves. -/

inductive Name where
  | q | p | s | left (m : Nat) | right (m : Nat)
deriving DecidableEq

def X : Nat → Term Name
  | 0 => pair (hole .q) (hole .q)
  | m+1 => pair (hole (.left m)) (X m)

def T : Nat → Term Name
  | 0 => pair (hole .s) (hole .p)
  | m+1 => pair (hole (.right m)) (T m)

def Y (m : Nat) := pair (hole .p) (T m)
def Z : Term Name := hole .s
def P (m : Nat) : Triple Name := triple (X m) (Y m) Z

theorem freshX (m : Nat) : ¬ occurs (.left m) (X m) := by
  suffices ∀ k, m ≤ k → ¬ occurs (.left k) (X m) from this m (by omega)
  induction m with
  | zero => simp [X,occurs]
  | succ m ih =>
    intro k h
    rw [X,occurs_pair]
    exact fun e => e.elim (fun eq => by
      have := Name.left.inj eq
      omega) (ih k (by omega))

theorem freshT (m : Nat) : ¬ occurs (.right m) (T m) := by
  suffices ∀ k, m ≤ k → ¬ occurs (.right k) (T m) from this m (by omega)
  induction m with
  | zero => simp [T,occurs]
  | succ m ih =>
    intro k h
    rw [T,occurs_pair]
    exact fun e => e.elim (fun eq => by
      have := Name.right.inj eq
      omega) (ih k (by omega))

theorem active (m : Nat) (v : Value) : (T m).eval (fun _ => v) = (X m).eval (fun _ => v) := by
  induction m with
  | zero => rw [T,X,eval_pair,eval_pair]; rfl
  | succ m ih => rw [T,X,eval_pair,eval_pair,ih]; rfl

theorem compare (m : Nat) (θ : Name → Value)
    (eq : (T m).eval θ = (X m).eval θ) : θ .s = θ .p := by
  induction m with
  | zero =>
    rw [T,X,eval_pair,eval_pair] at eq
    exact (inject eq).1.trans (inject eq).2.symm
  | succ m ih =>
    rw [T,X,eval_pair,eval_pair] at eq
    exact ih (inject eq).2

theorem success (m : Nat) : Admissible U D C (inst (P m)) := by
  refine (admissible_iff alphabet _).mpr ⟨fun _ h => h.elim,?_⟩
  intro i
  constructor
  · let θ : Name → Value := fun _ => c i
    refine ⟨_,⟨θ,fun _ => rfl⟩,(premise ..).mpr ?_⟩
    change (Y m).eval θ = f (c i) ((X m).eval θ)
    rw [Y,eval_pair,active m (c i)]
    rfl
  · rintro g ⟨θ,eq⟩ hd
    have e := (premise ..).mp hd
    rw [eq,eq] at e
    change (Y m).eval θ = f (c i) ((X m).eval θ) at e
    rw [Y,eval_pair] at e
    rw [conclusion,eq]
    exact (compare m θ (inject e).2).trans (inject e).1

def pad : Nat → Value → Value
  | 0, v => v
  | m+1, v => f a (pad m v)

def left (d : Value) : Name → Value
  | .q => d
  | _ => a

def right : Name → Value
  | .s => b
  | _ => a

theorem eval_X (m : Nat) (d : Value) : (X m).eval (left d) = pad m (f d d) := by
  induction m with
  | zero => rw [X,eval_pair]; rfl
  | succ m ih => rw [X,eval_pair,ih]; rfl

theorem eval_Y (m : Nat) : (Y m).eval right = f a (pad m (f b a)) := by
  suffices (T m).eval right = pad m (f b a) by rw [Y,eval_pair,this]; rfl
  induction m with
  | zero => rw [T,eval_pair]; rfl
  | succ m ih => rw [T,eval_pair,ih]; rfl

end JCA.Maximal.Example.Ladder
