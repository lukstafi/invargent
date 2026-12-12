import InvarGenT.Indexed.Arm

namespace InvarGenT.Indexed
open Symbolic SortModel

def each {k : Nat} (f : Fin k → F) := Form.conj (List.ofFn f)

theorem each_iff {k : Nat} (f : Fin k → F) (ρ : Val) :
    valid ρ (each f) ↔ ∀ i, valid ρ (f i) := by
  simp [valid,each,List.mem_ofFn]

inductive Number where
  | ref (x : Name) (args : Instance) (index : Num)
  | lit (n : Int)
  | add (l r : Number)
  | scale (k : Int) (v : Number)

namespace Number

def erase : Number → Expr
  | .ref x _ _ => .var x
  | .lit n => .lit n
  | .add a b => .add a.erase b.erase
  | .scale k v => .scale k v.erase

def index : Number → Num
  | .ref _ _ t => t
  | .lit n => .lit n
  | .add a b => .app Op.add a.index b.index
  | .scale k v => .app Op.mul (.lit k) v.index

def check (G : Globals) (Γ : Locals) : Number → F
  | .ref x args i => reference G Γ x args (.int i)
  | .lit _ => .top
  | .add a b => .and (a.check G Γ) (b.check G Γ)
  | .scale _ v => v.check G Γ

theorem typed {G : Globals} {Γ : Locals} {ρ : Val} (inv : Invariant) (c : Bool)
    {v : Number} (ok : valid ρ (v.check G Γ)) :
    Typed inv c (env G ρ Γ) v.erase (.int (val ρ v.index)) := by
  induction v generalizing c with
  | ref x args t => exact .var (reference_ok (t := .int t) ok)
  | lit n => exact .lit n
  | add l r ih jh => exact .add (ih false ok.1) (jh false ok.2)
  | scale k v ih => exact .scale k (ih false ok)

end Number

structure Guard where
  left : Number
  right : Number

def Guard.test (g : Guard) : Atom := .le g.left.index g.right.index

def guarded {k : Nat} (G : Globals) (Γ : Locals) (gs : Fin k → Guard) (body : F) :=
  Form.and (each fun i => .and ((gs i).left.check G Γ) ((gs i).right.check G Γ))
    (require (List.ofFn (fun i => (gs i).test)) body)

theorem guarded_ok {G : Globals} {Γ : Locals} {ρ : Val} {inv : Invariant} {c : Bool}
    {k : Nat} {gs : Fin k → Guard} {body : F} {e : Expr} {t : Ty}
    (ok : valid ρ (guarded G Γ gs body))
    (go : valid ρ body → Typed inv c (env G ρ Γ) e t) :
    Guarded inv c (env G ρ Γ) (fun i => (gs i).left.erase) (fun i => (gs i).right.erase) e t := by
  have numbers := (each_iff _ _).mp ok.1
  refine .guards (fun i => val ρ (gs i).left.index) (fun i => val ρ (gs i).right.index)
    (fun i => Number.typed _ false (numbers i).1)
    (fun i => Number.typed _ false (numbers i).2) ?_
  intro h
  apply go
  apply (require_iff _ _ _).mp ok.2
  intro a m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  exact h i

end InvarGenT.Indexed
