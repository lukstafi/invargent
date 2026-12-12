import JCA.Answers
import JCA.Instance.Reduction

namespace JCA.Binary.Signature

/-- The target has precisely two symbols, one constant and one binary
    constructor. The spare letter b in the old parser syntax is absent. -/
def arity (g : Bool) := if g then 2 else 0
abbrev T := Tree arity
abbrev Term (X : Type) := Pattern arity X
variable {X V : Type}

def atom : T := .node false (fun i => nomatch i)
def pair (l r : T) : T := .node true fun i => if i.val = 0 then l else r

def ground : Raw → T
  | .a | .b => atom
  | .hole x => nomatch x
  | .fork l r => pair (ground l) (ground r)

def embed : Bin X → Term X
  | .a | .b => .node false (fun i => nomatch i)
  | .hole x => .hole x
  | .fork l r => .node true fun i => if i.val = 0 then embed l else embed r

def back : T → Raw
  | .node false _ => .a
  | .node true args => .fork (back (args ⟨0,by decide⟩)) (back (args ⟨1,by decide⟩))

def reify : Term X → Bin X
  | .hole x => .hole x
  | .node false _ => .a
  | .node true args => .fork (reify (args ⟨0,by decide⟩)) (reify (args ⟨1,by decide⟩))

@[simp] theorem one_back (t : T) : One (back t) := by
  induction t with
  | node g args ih => cases g <;> simp [back,ih]

@[simp] theorem one_reify (t : Term X) : One (reify t) := by
  induction t with
  | hole => trivial
  | node g args ih => cases g <;> simp [reify,ih]

@[simp] theorem back_ground {t : Raw} (h : One t) : back (ground t) = t := by
  induction t with
  | a => rfl
  | b => exact h.elim
  | hole x => exact x.elim
  | fork l r ih jh =>
    change BinaryJCA.Tree.fork (back (ground l)) (back (ground r)) = _
    rw [ih h.1,jh h.2]

theorem two (i : Fin (arity true)) : i = ⟨0,by decide⟩ ∨ i = ⟨1,by decide⟩ := by
  have h : i.val < 2 := i.isLt
  simp only [Fin.ext_iff]; omega

@[simp] theorem ground_back (t : T) : ground (back t) = t := by
  induction t with
  | node g args ih =>
    cases g
    · rw [back,ground,atom]
      congr 1; funext i; exact nomatch i
    · rw [back,ground,pair]
      congr 1; funext i
      rcases two i with rfl | rfl <;> exact ih _

@[simp] theorem embed_reify (t : Term X) : embed (reify t) = t := by
  induction t with
  | hole => rfl
  | node g args ih =>
    cases g
    · rw [reify,embed]
      congr 1; funext i; exact nomatch i
    · rw [reify,embed]
      congr 1; funext i
      rcases two i with rfl | rfl <;> exact ih _

theorem evaluate (t : Bin X) (θ : X → Raw) :
    (embed t).eval (fun x => ground (θ x)) = ground (t.sub θ) := by
  induction t with
  | hole => rfl
  | a | b =>
    rw [embed,Pattern.eval,BinaryJCA.Tree.sub,ground,atom]
    congr 1; funext i; exact nomatch i
  | fork l r ih jh =>
    rw [embed, Pattern.eval, BinaryJCA.Tree.sub, ground, pair]
    congr 1; funext i
    split <;> assumption

def translate (E : List (Eqn V)) : Constraint arity V :=
  E.map fun e => ⟨embed e.1,embed e.2⟩

theorem holds_iff {E : List (Eqn V)} (h : Single E) {θ : V → Raw} (ok : ∀ v, One (θ v)) :
    Holds (translate E) (fun x => ground (θ x)) ↔ Satisfies E θ := by
  simp only [translate,Holds,List.forall_mem_map,evaluate,Satisfies]
  constructor
  · intro same e mem
    have l := one_sub (h e mem).1 (fun x _ => ok x)
    have r := one_sub (h e mem).2 (fun x _ => ok x)
    have eq := congrArg back (same e mem)
    rwa [back_ground l,back_ground r] at eq
  · exact fun same e mem => congrArg ground (same e mem)

end JCA.Binary.Signature

namespace JCA.Binary.Signature
variable {V X : Type} {rows : Bool → Row V}

theorem read_inst (p : V → Bin X) (θ : X → Raw) :
    inst (fun v => embed (p v)) (fun v => ground (read p θ v)) :=
  ⟨fun x => ground (θ x),fun _ => (evaluate _ _).symm⟩

theorem inst_read {p : V → Bin X} {g : V → T} (h : inst (fun v => embed (p v)) g) :
    ∃ θ : X → Raw, (∀ x, One (θ x)) ∧ g = fun v => ground (read p θ v) := by
  obtain ⟨ρ,eq⟩ := h
  refine ⟨fun x => back (ρ x),fun x => one_back _,?_⟩
  funext v
  simp only [read,← evaluate,ground_back,eq]

theorem pattern_iff (ok : ∀ b, (rows b).Single) {p : V → Bin X} (h : ∀ v, One (p v)) :
    PatternAnswer rows p ↔ Answers (fun b => translate (rows b).premise)
      (fun b => translate (rows b).conclusion) (inst (fun v => embed (p v))) := by
  constructor
  · intro a b
    constructor
    · obtain ⟨θ,one,sat⟩ := a.witness b
      exact ⟨_,read_inst p θ,(holds_iff (ok b).1 (read_one h one)).mpr sat⟩
    · intro g inst
      obtain ⟨θ,one,rfl⟩ := inst_read inst
      rw [holds_iff (ok b).1 (read_one h one),holds_iff (ok b).2 (read_one h one)]
      exact a.relevant b θ one
  · intro a
    refine ⟨h,?_,?_⟩
    · intro b
      obtain ⟨g,inst,sat⟩ := (a b).1
      obtain ⟨θ,one,rfl⟩ := inst_read inst
      exact ⟨θ,one,(holds_iff (ok b).1 (read_one h one)).mp sat⟩
    · intro b θ one sat
      exact (holds_iff (ok b).2 (read_one h one)).mp ((a b).2 _ (read_inst p θ)
        ((holds_iff (ok b).1 (read_one h one)).mpr sat))

theorem answer_iff (vars : Cover V) (ok : ∀ b, (rows b).Single) :
    HasAnswer (fun b => translate (rows b).premise) (fun b => translate (rows b).conclusion)
      ↔ ∃ (X : Type) (p : V → Bin X), PatternAnswer rows p := by
  rw [answers_are_patterns true vars.complete]
  constructor
  · rintro ⟨X,P,h⟩
    exact ⟨X,fun v => reify (P v),(pattern_iff ok (fun v => one_reify _)).mpr
      (by simpa using h)⟩
  · rintro ⟨X,p,h⟩
    exact ⟨_,_,(pattern_iff ok h.single).mp h⟩

end JCA.Binary.Signature

namespace JCA.Binary.Problem.Index
open Signature

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
  [DecidableEq I] (E : R.Index)

def D (b : Bool) := translate (E.reduce b).premise
def C (b : Bool) := translate (E.reduce b).conclusion

theorem one_equation (b : Bool) : (E.D b).length = 1 ∧ (E.C b).length = 1 := by
  simp only [D,C,translate,List.length_map]
  exact E.reduce_lengths b

/-- Existence of an answer by a finite conjunction of equations over
    the one-constant binary signature, with arbitrary extra variables.
    The two goals have separate consistency witnesses. -/
theorem reduction (base : Ground L) : HasAnswer E.D E.C ↔ ∃ env, R.Solves env :=
  (Signature.answer_iff E.variables E.reduce_single).trans (E.reduce_iff base)

end JCA.Binary.Problem.Index
