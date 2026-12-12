import JCA.Branching.Padding
import JCA.Branching.Lift

namespace JCA.Branching

open Pattern Binary Binary.Signature BinaryJCA.OneConstant

variable {S X V : Type} {r : S → Nat}

def identityFrames (r : S → Nat) : Frames r r where
  frame s := .node s hole

theorem id_keeps (r : S → Nat) : (identityFrames r).Keeps := fun _ i => ⟨i,rfl⟩

@[simp] theorem id_term (p : Pattern r X) : (identityFrames r).term p = p := by
  induction p with
  | hole => rfl
  | node s args ih =>
    rw [Frames.term]
    change (node s hole).sub _ = _
    rw [sub]
    congr 1
    funext i; exact ih i

@[simp] theorem id_translate (D : Constraint r X) : (identityFrames r).translate D = D := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    change (identityFrames r).eqn e :: (identityFrames r).translate D = _
    simp [Frames.eqn,ih]

namespace Frames

variable (F : Frames arity r)

def read (g : V → Tree r) (t : Bin V) := (F.term (embed t)).eval g

theorem read_fork_iff (keep : F.Keeps) (g : V → Tree r) (x y z w : Bin V) :
    F.read g (.fork x y) = F.read g (.fork z w) ↔
      F.read g x = F.read g z ∧ F.read g y = F.read g w := by
  simp only [read,embed,term,eval_sub]
  constructor
  · exact fun h => ⟨recover (keep true ⟨0,by decide⟩) h,recover (keep true ⟨1,by decide⟩) h⟩
  · rintro ⟨l,r⟩
    apply congr_eval
    intro i _
    split <;> assumption

theorem unpack (keep : F.Keeps) (g : V → Tree r) (eqs : List (Binary.Eqn V)) :
    Holds (F.translate (Signature.translate [bundle eqs])) g ↔
      ∀ e ∈ eqs, F.read g e.1 = F.read g e.2 := by
  simp only [Holds,Frames.translate,Signature.translate,bundle,List.forall_mem_map,
    List.forall_mem_singleton,eqn]
  change F.read g (pack _) = F.read g (pack _) ↔ _
  induction eqs with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,pack,List.forall_mem_cons,read_fork_iff F keep,ih,true_and]

end Frames

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H}

open Binary.Problem

def rhs (D : R.Plan) (row : Bool) (s : R.Slot) : Term R.Var :=
  embed (D.openValue row R.symbolic s)

theorem unpack_premise [DecidableEq I] (E : R.Index) (F : Frames arity r)
    (keep : F.Keeps) (g : R.Var → Tree r) (row : Bool) :
    Holds (F.translate (E.D row)) g ↔
      ∀ s, g (.inr s) = (F.term (rhs E.plan row s)).eval g := by
  change Holds (F.translate (Signature.translate [bundle ((E.equations E.plan row).premise)])) g ↔ _
  rw [F.unpack keep]
  constructor
  · exact fun h s => h _ (List.mem_map.mpr ⟨s,E.slots.complete s,rfl⟩)
  · intro h e mem
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
    exact h s

theorem source_premise [DecidableEq I] (E : R.Index) (g : R.Var → T) (row : Bool) :
    Holds (E.D row) g ↔ ∀ s, g (.inr s) = (rhs E.plan row s).eval g := by
  simpa using unpack_premise E (identityFrames arity) (id_keeps _) g row

theorem other_fork (D : R.Plan) (row : Bool) (s : R.Slot) (h : R.group s.owner ≠ row) :
    ∃ l t, D.openValue row R.symbolic s = .fork l t := by
  rw [Plan.openValue,if_neg h]
  split <;> exact ⟨_,_,rfl⟩

namespace Padding
variable (P : Padding r)

theorem checked_rhs (D : R.Plan) (row : Bool) (s : R.Slot) (h : R.group s.owner = row) :
    P.pad.term (rhs D row s) = P.null := by
  rw [rhs,Plan.openValue,if_pos h,embed,Frames.term]
  exact P.sub_null _

theorem other_rhs (D : R.Plan) (row : Bool) (s : R.Slot) (h : R.group s.owner ≠ row) :
    ∃ l t, P.pad.term (rhs D row s) = P.pair l t := by
  obtain ⟨l,t,eq⟩ := other_fork D row s h
  rw [rhs,eq,embed,Frames.term]
  exact ⟨_,_,P.sub_pair _ _ _⟩

theorem rooted_rhs (D : R.Plan) (row : Bool) (s : R.Slot) :
    Rooted (P.pad.term (rhs D row s)) := by
  by_cases h : R.group s.owner = row
  · rw [P.checked_rhs D _ _ h]
    exact ⟨_,_,rfl⟩
  · obtain ⟨l,t,eq⟩ := P.other_rhs D _ _ h
    rw [eq]; exact ⟨_,_,rfl⟩

end Padding
end JCA.Branching
