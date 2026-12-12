import JCA.Restricted.Tagged

namespace JCA.Restricted.Separate
open Binary Binary.Problem Binary.Signature Pattern Branching Programs
open Tagged (old key tag key_inj tag_eval old_eq)

variable {V H X : Type} (P : Program Tagged.rank X)

def pack (q : V → Pattern Tagged.rank H) : List V → Pattern Tagged.rank H
  | [] => old.term leaf
  | v :: vs => tag false (q v) (pack q vs)

def spine (q : V → P.Term H) : List V → P.Term H
  | [] => P.extend.term (old.term leaf)
  | v :: vs => Tagged.mark P false (q v) (spine q vs)

def tuple (g : V → P.Ty) : List V → P.Ty
  | [] => (Tagged.pad P).alphabet.base
  | v :: vs => key P false (g v) (tuple g vs)

theorem nil_eval (θ : H → P.Ty) :
    (P.extend.term (old.term leaf)).eval θ = (Tagged.pad P).alphabet.base := by
  rw [old_eq,leaf,Padding.pad,Frames.term,Padding.sub_null,Padding.null,eval,Padding.alphabet]
  congr 1; funext j; exact nomatch j

theorem pack_eval (q : V → Pattern Tagged.rank H) (vs : List V) (θ : H → P.Ty) :
    (P.extend.term (pack q vs)).eval θ = tuple P (fun v => (P.extend.term (q v)).eval θ) vs := by
  induction vs with
  | nil => exact nil_eval _ _
  | cons x xs ih => rw [pack,tag_eval,ih,tuple]

theorem spine_eval (q : V → P.Term H) (vs : List V) (θ : H → P.Ty) :
    (spine P q vs).eval θ = tuple P (fun v => (q v).eval θ) vs := by
  induction vs with
  | nil => exact nil_eval _ _
  | cons x xs ih => rw [spine,Tagged.key_eval,ih,tuple]

theorem tuple_inj (vs : Cover V) {g h : V → P.Ty} :
    tuple P g vs.items = tuple P h vs.items ↔ g = h := by
  refine ⟨fun eq => ?_,fun eq => eq ▸ rfl⟩
  have get (xs : List V) (e : tuple P g xs = tuple P h xs) : ∀ x ∈ xs, g x = h x := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨_,a,b⟩ := key_inj P e
      exact List.forall_mem_cons.mpr ⟨a,ih b⟩
  exact funext fun x => get _ eq x (vs.complete x)

theorem left (i : Bool) (a b : P.Ty) : a.nodes < (key P i a b).nodes :=
  Tree.smaller (g := .original (.inr i)) (rank := P.rank)
    (fun j => if j.val = 0 then a else b) ⟨0,Nat.zero_lt_succ _⟩

theorem right (i : Bool) (a b : P.Ty) : b.nodes < (key P i a b).nodes :=
  Tree.smaller (g := .original (.inr i)) (rank := P.rank)
    (fun j => if j.val = 0 then a else b) ⟨1,Nat.lt_succ_self _⟩

theorem larger (vs : Cover V) (g : V → P.Ty) (v : V) :
    (g v).nodes < (tuple P g vs.items).nodes := by
  have get (xs : List V) (h : v ∈ xs) : (g v).nodes < (tuple P g xs).nodes := by
    induction xs with
    | nil => cases h
    | cons x xs ih =>
      rw [tuple]
      cases List.mem_cons.mp h with
      | inl e => subst x; exact left _ _ _ _
      | inr e => exact Nat.lt_trans (ih e) (right _ _ _ _)
  exact get _ (vs.complete v)

end JCA.Restricted.Separate
