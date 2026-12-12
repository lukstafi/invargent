import JCA.Restricted.Readout

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable (A : Spec X Y) [DecidableEq X] [DecidableEq Y]

local notation "P" => A.program
local notation "T" => A.program.Ty

def base (i : Bool) (u : A.Data → T) : X ⊕ A.Gate → T :=
  Sum.elim (fun x => (A.old (A.gate (A.entry i x))).eval u) (fun v => u (.inr v))

def atBase : X ⊕ A.Gate → A.Public
  | .inl x => .inl x
  | .inr v => .inr (.inl v)

def read (i : Bool) (u : A.Data → T) (t : T) : A.Public → T
  | .inl x => A.base i u (.inl x)
  | .inr (.inl v) => u (.inr v)
  | .inr (.inr b) => if b = i then t else A.marker i u

theorem read_base (i : Bool) (u : A.Data → T) (t : T) (v : X ⊕ A.Gate) :
    A.read i u t (A.atBase v) = A.base i u v := by cases v <;> rfl

theorem copied (i : Bool) (u : A.Data → T) (y : Y) :
    A.base i u (.inl (A.copy y)) = u (.inl y) := by
  have h : (A.entry i (A.copy y)).val = hole y := A.residual i y
  generalize he : A.entry i (A.copy y) = v at h
  rcases v with ⟨q,hq⟩
  change q = hole y at h
  subst q
  rw [base,Sum.elim_inl,he]
  rfl

theorem protected_value (i : Bool) (u : A.Data → T) (v : X ⊕ A.Gate) :
    (A.base i u v).nodes < (A.marker i u).nodes := by
  let p : A.Block := v.elim .inl (fun w => .inr (.inl w))
  obtain ⟨j,h⟩ := List.mem_iff_get.mp (A.block.both.complete (p,false))
  have e : A.args i u (A.block.both.items.get j) = A.base i u v := by
    rw [h]; cases v <;> rfl
  rw [← e]
  exact Tree.smaller (g := .original (.inl (.inr i))) (rank := (P).rank)
    (fun j => A.args i u (A.block.both.items.get j)) j

def box (g : A.Public → T) : T :=
  .node (.original (.inr ())) fun j => g (A.public.items.get j)

def tuple (q : A.Public → (P).Term H) : (P).Term H :=
  node (.original (.inr ())) fun j => q (A.public.items.get j)

theorem box_inj {g h : A.Public → T} (e : A.box g = A.box h) : g = h := by
  funext p
  obtain ⟨j,eq⟩ := List.mem_iff_get.mp (A.public.complete p)
  exact eq ▸ congrFun (eq_of_heq (Tree.node.inj e).2) j

theorem tuple_eval (q : A.Public → (P).Term H) (θ : H → T) :
    (A.tuple q).eval θ = A.box (fun v => (q v).eval θ) := rfl

theorem eval_wrap {Z : Type} (i : Bool) (q : A.Block × Bool → Pattern A.rank Z)
    (θ : Z → T) : ((P).extend.term (A.wrap i q)).eval θ =
      A.key i (fun v => ((P).extend.term (q v)).eval θ) := rfl

theorem col_eq (i : Bool) (b : A.Field → T) (v : A.Public) :
    ((P).extend.term (A.col i v)).eval b =
      A.read i (fun z => b (.inl z)) (b (.inr ())) v := by
  rcases v with x|(v|b)
  · rw [col,← Frames.sub_term,eval_sub]; rfl
  · rfl
  rw [col,read]
  split
  · rfl
  · rw [eval_wrap,marker]
    apply congrArg (A.key i)
    funext p
    rw [← Frames.sub_term,eval_sub]; rfl

theorem intro_eq (i : Bool) (b : A.Field → T) :
    (P).introIndices i b () = A.box (A.read i (fun z => b (.inl z)) (b (.inr ()))) :=
  congrArg (A.box) (funext (A.col_eq i b))

theorem use_iff (i : Bool) (b : A.Field → T) :
    inst (use P i) b ↔ A.Diagonal i (b (.inr ())) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun z => c (.inr z),h (.inr ())⟩
  · rintro ⟨d,e⟩
    refine ⟨Sum.elim (fun z => b (.inl z)) d,?_⟩
    rintro (z|_)
    · rfl
    · exact e

end Spec
end JCA.Restricted.Shallow
