import JCA.Designated.Joint
import JCA.Designated.Tables

namespace JCA.Designated.DAG
open Pattern Certificate

variable {S : Type} {rank : S → Nat} {n : Nat}
    {U K : Mask n} {order : Comparison n}

def Primitive (U K : Mask n) (order : Comparison n) (e : Eqn rank (Fin n)) :=
  Scoped U K order (embedEq e) ∨
    ((∃ x, e.lhs = hole x) ∧ (originalGame U).Wins [e])

def Normal (U K : Mask n) (order : Comparison n) (mode : Rule) (E : System rank n) :=
  mode ≠ .strong → ∀ e ∈ E, Primitive U K order e

def applyEq (f : Term rank n → Term rank n) (e : Eqn rank (Fin n)) : Eqn rank (Fin n) :=
  ⟨f e.lhs,f e.rhs⟩

def applyAll (f : Term rank n → Term rank n) (E : System rank n) := E.map (applyEq f)

structure Restrict (f : Term rank n → Term rank n) : Prop where
  hole : ∀ i, f (.hole i) = .hole i
  support : ∀ t i, occurs i (f t) → occurs i t

theorem preserve_primitive (A : Alphabet rank) {I : Information (Fin n)}
    {f : Term rank n → Term rank n} (r : Restrict f) (x : Fin n) (p : Term rank n)
    (ok : I.Wins [⟨hole x,p⟩]) : I.Wins [⟨hole x,f p⟩] := by
  classical
  obtain ⟨G,scope,win⟩ := (Information.generic A).mp ok
  have eq : G x = p.sub G := win _ (.head _)
  cases p with
  | hole y => rw [r.hole]; exact ok
  | node g args =>
    let t := node g args
    have computed : ¬ I.source x := by
      intro h
      rw [scope.1 x h,sub] at eq
      contradiction
    have no : ¬ occurs x (f t) := by
      intro o
      have raw := r.support t x o
      have same : (hole x).eval (fun i => (G i).eval (fun _ => A.base)) =
          t.eval (fun i => (G i).eval (fun _ => A.base)) :=
        win.instances (fun _ => A.base) _ (.head _)
      exact Walk.absent (.left x t (by unfold t; intro h; cases h)) same raw
    let H := fun i => if i = x then (f t).sub G else G i
    apply Information.realize (G := H)
    · constructor
      · intro i hi
        exact (if_neg (fun e : i = x => computed (e ▸ hi))).trans (scope.1 i hi)
      · intro i h j occ
        unfold H at occ
        split at occ
        · rename_i e
          subst i
          apply scope.2 x computed
          rw [eq,occurs_sub]
          obtain ⟨k,a,b⟩ := (occurs_sub ..).mp occ
          exact ⟨_,r.support _ _ a,b⟩
        · exact scope.2 _ h _ occ
    · intro e m
      obtain rfl := List.mem_singleton.mp m
      change H x = (f t).sub H
      rw [show H x = (f t).sub G from if_pos rfl]
      exact congr_sub _ (fun i o => (if_neg (fun e : i = x => no (e ▸ o))).symm)

theorem primitive_valid (A : Alphabet rank) {f : Term rank n → Term rank n}
    (r : Restrict f) (e : Eqn rank (Fin n)) (h : Primitive U K order e)
    (fail : ¬ Scoped U K order (embedEq e)) :
    Valid U [embedEq (applyEq f e)] := by
  obtain ⟨⟨x,eq⟩,w⟩ := h.resolve_left fail
  apply (original_iff U [applyEq f e]).mpr
  cases e with
  | mk l p =>
    change l = hole x at eq
    subst l
    simp only [applyEq,r.hole]
    exact preserve_primitive A r _ _ w

end JCA.Designated.DAG
