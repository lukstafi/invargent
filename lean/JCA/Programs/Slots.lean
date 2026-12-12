import JCA.Programs.Relabel

namespace JCA.Programs.Fixed
open Pattern Branching Binary Binary.Signature Binary.Problem BinaryJCA.OneConstant

variable {G I H X Y : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    (E : R.Index) (l : I → Source L H)

def change (R : Problem L H) (l : I → Source L H) : Problem L H := { R with lhs := l }

def index : (change R l).Index := ⟨E.goals,E.data,E.checks⟩

def backSlot : (change R l).Slot → R.Slot
  | ⟨i,.last,b⟩ => ⟨i,.last,b⟩
  | ⟨i,.hyp k mem s,b⟩ => ⟨i,.hyp k mem s,b⟩

def newSlot : R.Slot → (change R l).Slot
  | ⟨i,.last,b⟩ => ⟨i,.last,b⟩
  | ⟨i,.hyp k mem s,b⟩ => ⟨i,.hyp k mem s,b⟩

@[simp] theorem back_new (s : R.Slot) : backSlot l (newSlot l s) = s := by
  rcases s with ⟨_,(_|_),_⟩ <;> rfl

@[simp] theorem new_back (s : (change R l).Slot) : newSlot l (backSlot l s) = s := by
  rcases s with ⟨_,(_|_),_⟩ <;> rfl

def toOld : (change R l).Var → R.Var := Sum.map id (backSlot l)
def toNew : R.Var → (change R l).Var := Sum.map id (newSlot l)

@[simp] theorem label_left (x : (change R l).Var) : toNew l (toOld l x) = x := by
  cases x <;> simp [toNew,toOld]

theorem sub_embed (p : Bin X) (f : X → Bin Y) :
    embed (p.sub f) = (embed p).sub (fun x => embed (f x)) := by
  induction p with
  | a | b =>
    rw [BinaryJCA.Tree.sub,embed,embed,sub]
    congr 1; funext j; exact nomatch j
  | hole => rfl
  | fork left right ha hb =>
    rw [BinaryJCA.Tree.sub,embed,embed,sub]
    congr 1; funext j; split <;> assumption

theorem read_sub {S : Type} {r : S → Nat} (F : Frames arity r)
    (p : Bin X) (f : X → Bin Y) (g : Y → Tree r) :
    F.read g (p.sub f) = F.read (fun x => F.read g (f x)) p := by
  simp only [Frames.read,sub_embed,← F.sub_term,eval_sub]

def body (R : Problem L H) : R.Tuple (Coord H I) where
  coord c := .hole c
  slot _ := .a

/-- Slot right sides mention coordinates, never other slots. -/
theorem subst_open (D : R.Plan) (i : Bool) (s : R.Slot) :
    (D.openValue i (body R) s).sub (fun c => .hole (.inl c)) = D.openValue i R.symbolic s := by
  have markEq : (D.openMark (body R) s).sub (fun c => .hole (.inl c)) =
      D.openMark R.symbolic s := by
    simp only [Plan.openMark,BinaryMarker.mark,generator,BinaryJCA.Tree.sub,sub_constTree,
      pack_sub,List.map_map]
    rfl
  have tailEq : (s.edge.openTail (body R).inputs).sub (fun c => .hole (.inl c)) =
      s.edge.openTail R.symbolic.inputs := by
    cases s.edge with
    | hyp => exact sub_constTree _ _
    | last =>
      simp only [Use.openTail,suffix_sub,List.map_cons,List.map_nil,encode_sub]
      rfl
  unfold Plan.openValue
  split
  · rfl
  · split
    · rw [patch_sub,tailEq,markEq]
    · exact markEq

variable [DecidableEq I]

theorem unchanged (i : Bool) (s : (change R l).Slot) :
    (index E l).plan.openValue i (body (change R l)) s =
      E.plan.openValue i (body R) (backSlot l s) := by
  rcases s with ⟨_,(_|_),_⟩ <;> rfl

def D := relabel (toOld l) (index E l).D
def C := relabel (toOld l) (index E l).C

theorem reduction (base : Ground L) :
    HasAnswer (D E l) (C E l) ↔ ∃ d, (change R l).Solves d :=
  (relabel_iff (toOld l) (toNew l) (label_left l) (index E l).variables E.variables
    (index E l).D (index E l).C).trans ((index E l).reduction base)

end JCA.Programs.Fixed
