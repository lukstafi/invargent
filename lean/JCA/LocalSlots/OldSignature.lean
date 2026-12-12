import JCA.LocalSlots.Transport

namespace JCA.LocalSlots.Old
open Programs Pattern Branching

variable {S T X H B G : Type} {r : S → Nat} {k : T → Nat}

variable (P : Program r X)

def Accept (q : X → Pattern r H) := ∀ i, Form q (P.K i) (P.U i)

def extend (q : X → Pattern r H) := fun x => P.extend.term (q x)

theorem lift (A : Alphabet r) {q : X → Pattern r H} (ok : Accept P q) :
    Restricted.Accept P (extend P q) :=
  fun i => forward P.xs q _ _ (P.beta i) A P.extend P.keeps (ok i)

def erase (a : Tree r) : Frames P.rank r where
  frame
    | .original s => node s hole
    | _ => Pattern.lift a

theorem evaluate (a : Tree r) (p : Pattern r H) (θ : H → P.Ty) :
    (erase P a).tree ((P.extend.term p).eval θ) =
      p.eval (fun z => (erase P a).tree (θ z)) := by
  induction p with
  | hole => rfl
  | node s f ih =>
    simp only [Program.extend,erase,Frames.tree,Frames.term,sub,eval] at *
    exact congrArg _ (funext ih)

theorem right_inverse (a t : Tree r) : (erase P a).tree (P.extend.tree t) = t := by
  induction t with
  | node s f ih =>
    simp only [Program.extend,erase,Frames.tree,eval] at *
    exact congrArg _ (funext ih)

theorem reflect (a : Tree r) {q : X → Pattern r H} (ok : Restricted.Accept P (extend P q)) :
    Accept P q := by
  intro i
  constructor
  · obtain ⟨_,⟨θ,e⟩,b,h⟩ := (ok i).1
    refine ⟨_,⟨fun z => (erase P a).tree (θ z),fun _ => rfl⟩,
      ⟨fun y => (erase P a).tree (b y),fun x => ?_⟩⟩
    dsimp only
    rw [← evaluate,← evaluate]
    exact congrArg _ ((e x).symm.trans (h x))
  · rintro _ ⟨θ,e⟩ b rfl
    have eq : (fun x => ((extend P q) x).eval (fun z => P.extend.tree (θ z))) =
        P.introIndices i (fun y => P.extend.tree (b y)) := by
      funext x
      rw [extend,Program.introIndices,Frames.eval_term,Frames.eval_term,← e]
    obtain ⟨c,h⟩ := (ok i).2 _ ⟨_,fun _ => rfl⟩ _ eq
    refine ⟨fun z => (erase P a).tree (c z),fun y => ?_⟩
    rw [← evaluate,← right_inverse P a (b y)]
    exact congrArg _ (h y)

theorem old_iff (A : Alphabet r) (q : X → Pattern r H) :
    Accept P q ↔ Restricted.Accept P (extend P q) :=
  ⟨lift P A,reflect P A.base⟩

def encode (B : Padding r) : Frames P.rank r where
  frame
    | .original s => node s hole
    | _ => B.pad.term (list hole)

theorem keeps (B : Padding r) : (encode P B).Keeps := by
  intro s j
  cases s with
  | original => exact ⟨j,rfl⟩
  | tag | field | result | arrow =>
    exact keep B.pad B.pad_keeps (occurs_list hole j rfl)

theorem original (B : Padding r) (q : Pattern r H) :
    (encode P B).term (P.extend.term q) = q := by
  induction q with
  | hole => rfl
  | node s f ih =>
    simp only [Program.extend,encode,Frames.term,sub] at *
    exact congrArg _ (funext ih)

/-- A branching old alphabet already has the room to serialize
    any use of T, E, R and the arrow. No separation is needed here. -/
theorem branching (B : Padding r) {q : X → P.Term H} (ok : Restricted.Accept P q) :
    Accept P (fun x => (encode P B).term (q x)) := by
  intro i
  have yes := carry P _ (keeps P B) ok i
  simp only [Restricted.intro,Restricted.use,original] at yes
  exact yes

end JCA.LocalSlots.Old
