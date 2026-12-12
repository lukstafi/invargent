import JCA.Restricted.Readout

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable (A : Spec X Y) [DecidableEq Y]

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

theorem smaller (i : Bool) (u : A.Data → T) (v : A.Data) :
    (u v).nodes < (A.marker i u).nodes := by
  obtain ⟨j,h⟩ := List.mem_iff_get.mp (A.block.complete (.inl v))
  have e : A.args i u (A.block.items.get j) = u v := by rw [h]; rfl
  rw [← e]
  exact Tree.smaller (g := .original (.inl (.inr i))) (rank := (P).rank)
    (fun j => A.args i u (A.block.items.get j)) j

theorem protected_value (i : Bool) (u : A.Data → T) (v : X ⊕ A.Gate)
    {x : H} {θ : H → T} {q : (P).Term H}
    (eq : θ x = A.marker i u) (hit : q.eval θ = A.base i u v) :
    ¬ occurs x q := by
  have avoid (z : A.Data) (p : (P).Term H) (same : p.eval θ = u z) : ¬ occurs x p := by
    intro h
    have le := occurs_size h θ
    rw [eq,same] at le
    exact Nat.not_le_of_gt (A.smaller i u z) le
  cases v with
  | inr w => exact avoid (.inr w) q hit
  | inl a =>
    rw [base,Sum.elim_inl] at hit
    generalize A.entry i a = w at hit
    rcases w with ⟨(y|⟨s,args⟩),h⟩
    · exact avoid (.inl y) q hit
    · simp only [gate,old,code,Program.extend,Frames.term,sub,eval] at hit
      cases q with
      | hole y =>
        intro occ
        cases (show x = y from occ)
        rw [eval,eq] at hit
        cases (Tree.node.inj hit).1
      | node t f =>
        obtain ⟨rfl,e⟩ := Tree.node.inj hit
        rintro ⟨j,occ⟩
        exact avoid _ (f j) (congrFun (eq_of_heq e) j) occ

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

theorem eval_wrap {Z : Type} (i : Bool) (q : A.Block → Pattern A.rank Z)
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
  · rfl

theorem intro_eq (i : Bool) (b : A.Field → T) :
    (P).introIndices i b () = A.box (A.read i (fun z => b (.inl z)) (b (.inr ()))) :=
  congrArg (A.box) (funext (A.col_eq i b))

theorem use_iff (i : Bool) (b : A.Field → T) :
    inst (use P i) b ↔ A.Diagonal i (b (.inr ())) := by
  have eq (c : A.Param → T) : (use P i (.inr ())).eval c =
      A.key i (fun p => (A.old (A.demand p)).eval (fun z => c (.inr z))) := by
    change ((P).extend.term (A.U i (.inr ()))).eval c = _
    rw [U,eval_wrap]
    apply congrArg (A.key i)
    funext p
    rw [← Frames.sub_term,eval_sub]; rfl
  constructor
  · rintro ⟨c,h⟩
    exact ⟨fun z => c (.inr z),(h (.inr ())).trans (eq c)⟩
  · rintro ⟨d,e⟩
    refine ⟨Sum.elim (fun z => b (.inl z)) d,?_⟩
    rintro (z|_)
    · rfl
    · exact e.trans (eq (Sum.elim (fun z => b (.inl z)) d)).symm

end Spec
end JCA.Restricted.Shallow
