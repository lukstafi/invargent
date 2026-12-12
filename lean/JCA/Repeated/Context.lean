import JCA.Repeated.ReadInput

/- A single ground position varies. Every fork above it has precisely
   one varying child, and the other child is a fixed term. -/
namespace JCA.Repeated
open Branching Binary BinaryJCA.OneConstant

inductive Context {X W : Type} (f : W → W → W) (b : X → W) : (X → W) → Prop
  | hole : Context f b b
  | left {g : X → W} (path : Context f b g) (t : W) :
      Context f b (fun x => f (g x) t)
  | right {g : X → W} (t : W) (path : Context f b g) :
      Context f b (fun x => f t (g x))

namespace Context

variable {X Y Z : Type}

theorem map {f : Y → Y → Y} {u v : X → Y} (h : Context f u v)
    (w : Y → Z) (g : Z → Z → Z) (law : ∀ x y, w (f x y) = g (w x) (w y)) :
    Context g (fun x => w (u x)) (fun x => w (v x)) := by
  induction h with
  | hole => exact .hole
  | left _ t ih => simp only [law]; exact .left ih (w t)
  | right t _ ih => simp only [law]; exact .right (w t) ih

abbrev RawPath (u v : X → Bin Y) := Context BinaryJCA.Tree.fork u v

variable {u v : X → Bin Y}

theorem wrappers (h : RawPath u v) (i n : Nat) :
    RawPath u (fun x => wrap i n (v x)) := by
  induction n generalizing i with
  | zero => exact h
  | succ n ih =>
    simp only [wrap,makeMacro,pack]
    exact .right _ (.left (.right _ (ih (i+1))) _)

theorem l (h : RawPath u v) (t : Bin Y) (L : Layout Z) (z : Z) :
    RawPath u (fun x => suffix L 0 z [v x,t]) :=
  wrappers (.right _ (.left (.right _ h) _)) _ _

theorem r (t : Bin Y) (h : RawPath u v) (L : Layout Z) (z : Z) :
    RawPath u (fun x => suffix L 0 z [t,v x]) :=
  wrappers (.right _ (.right _ (.left (.right _ h) _))) _ _

open History
variable {A B U : Type} [DecidableEq A] (ls : Cover A) (rs : Table A)

def enc (p : Expr A (Fin 6)) : Bin (Option (Fin 6)) :=
  encode (catalog ls rs) (fun i => .hole (some i)) p

theorem enc_pair (x y : Expr A (Fin 6)) :
    enc ls rs (binary x y) = suffix (catalog ls rs) 0 (.inl none) [enc ls rs x,enc ls rs y] := by
  rw [enc,binary,encode,List.ofFn_succ,List.ofFn_succ,List.ofFn_zero]
  rfl

theorem packed [DecidableEq B] [DecidableEq U] (ls : Cover (Label A B U))
    (rs : Table (Label A B U)) (input : X → T B) :
    RawPath (fun x => enc ls rs (literal ((input x).map Label.out)))
      (fun x => Rules.goalExpr (L := catalog ls rs) (Diagram.first (input x))) := by
  let L := catalog ls rs
  change RawPath _ (fun x => suffix L 0 (.inr ()) [enc ls rs (Diagram.first (input x)),.hole none])
  simp only [Diagram.first,Diagram.bundle,enc_pair]
  exact l (r _ (r _ (r _ (r _ (l .hole _ _ _) _ _) _ _) _ _) _ _) _ _ _

end Context
end JCA.Repeated
