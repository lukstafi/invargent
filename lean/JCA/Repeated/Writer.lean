import JCA.Repeated.LiteralSite

namespace JCA.Repeated
open Branching Binary History Pattern Size

variable {S X A : Type} {r : S → Nat} (P : Padding r)

namespace Position

/-- Ground tree construction with a single input position. -/
def enclose : Position r Empty → Tree r → Tree r
  | .root,t => t
  | .left q u,t => (kit P).fork (enclose q t) (u.eval Empty.elim)
  | .right u q,t => (kit P).fork (u.eval Empty.elim) (enclose q t)

theorem ground {a b : X → Tree r} (h : Context (kit P).fork a b) :
    ∃ q : Position r Empty, ∀ x, q.enclose P (a x) = b x := by
  induction h with
  | hole => exact ⟨.root,fun _ => rfl⟩
  | left _ t ih =>
    obtain ⟨q,ok⟩ := ih
    exact ⟨.left q (lift t),fun x => by rw [enclose,ok,eval_lift]⟩
  | right t _ ih =>
    obtain ⟨q,ok⟩ := ih
    exact ⟨.right (lift t) q,fun x => by rw [enclose,ok,eval_lift]⟩

/-- Count the fresh nodes when filling the hole of a fixed context.
    The old tree is used once. -/
def cost : Position r Empty → Nat
  | .root => 0
  | .left q u | .right u q => cost q + (u.eval Empty.elim).nodes + (r P.f - 1)

theorem built (q : Position r Empty) (t : Tree r) :
    (q.enclose P t).nodes = t.nodes + q.cost P := by
  have branch := P.branch
  induction q with
  | root => rfl
  | left q u ih =>
    have s := (kit P).fork_size (q.enclose P t) (u.eval Empty.elim)
    change _ + 1 = _ + r P.f at s
    rw [cost,enclose]
    omega
  | right u q ih =>
    have s := (kit P).fork_size (u.eval Empty.elim) (q.enclose P t)
    change _ + 1 = _ + r P.f at s
    rw [cost,enclose]
    omega

end Position

structure Writer (A : Type) (r : S → Nat) where
  initial : Tree r
  extend : A → Position r Empty
  finish : Position r Empty

namespace Writer
variable (W : Writer A r)

def fold (t : Tree r) (w : List A) :=
  w.foldl (fun u a => (W.extend a).enclose P u) t

def build (w : List A) := W.finish.enclose P (W.fold P W.initial w)

theorem fold_nodes (t : Tree r) (w : List A) :
    (W.fold P t w).nodes = t.nodes + (w.map fun a => (W.extend a).cost P).sum := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    change (W.fold P ((W.extend a).enclose P t) w).nodes = _
    rw [ih,Position.built,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem nodes (w : List A) :
    (W.build P w).nodes = (W.build P []).nodes + (w.map fun a => (W.extend a).cost P).sum := by
  simp only [build,Position.built,fold_nodes,List.map_nil,List.sum_nil]
  omega

end Writer

end JCA.Repeated
