import JCA.Restricted.Separate

namespace JCA.Restricted.Separate
open Binary Binary.Problem Binary.Signature Pattern Branching Programs
open Tagged (old key tag key_inj tag_eval old_eq)

variable {G I H X : Type} {L : Layout (G ⊕ I)} {R : Problem L H}
    [DecidableEq H] [DecidableEq I] (E : R.Index)

local notation "P" => program E
local notation "B" => Tagged.pad P
local notation "F" => Padding.pad B
local notation "D" => Padding.rows B E.D
local notation "C" => Padding.rows B E.C
local notation "Vs" => E.variables.sum bits

abbrev before (g : Public R → (P).Ty) (v : R.Var) := g (.inl v)

def part (g : R.Var → (P).Ty) (p : Term R.Var) :=
  key P false (tuple P g E.variables.items) (((F).term p).eval g)

def marker (i : Bool) (g : R.Var → (P).Ty) :=
  key P i (part E g (con E i).lhs) (part E g (con E i).rhs)

theorem fresh (i : Bool) (g : R.Var → (P).Ty) (x : R.Var) :
    (g x).nodes < (marker E i g).nodes :=
  Nat.lt_trans (larger P E.variables g x)
    (Nat.lt_trans (left P false _ _) (left P i _ _))

theorem diagonal (i : Bool) (g : R.Var → (P).Ty) :
    (∃ u, marker E i g = key P i u u) ↔ Holds (C i) g := by
  rw [Padding.rows,singleton E i]
  simp only [Frames.translate,Frames.eqn,List.map_cons,List.map_nil,Holds,List.mem_singleton,forall_eq]
  constructor
  · rintro ⟨u,e⟩
    obtain ⟨_,l,r⟩ := key_inj P e
    exact (key_inj P (l.trans r.symm)).2.2
  · intro e
    unfold marker part
    rw [e]
    exact ⟨_,rfl⟩

def Pre (i : Bool) (g : Public R → (P).Ty) :=
  Holds (D i) (before E g) ∧ g (.inr true) = marker E i (before E g)

def Post (i : Bool) (g : Public R → (P).Ty) :=
  ∃ u, g (.inr false) = key P i u u

def readings (i : Bool) (b : Field H I → (P).Ty) (v : Public R) :=
  ((P).extend.term (columns E i v)).eval b

theorem read_old (i : Bool) (b : Field H I → (P).Ty) (v : R.Var) :
    before E (readings E i b) v =
      ((F).term (Fixed.K E i v)).eval (fun y => b (.inl y)) := by
  rw [before,readings,columns,oldK,← Frames.sub_term,eval_sub,old_eq]
  rfl

theorem read_half (i : Bool) (b : Field H I → (P).Ty) (p : Term R.Var) :
    ((P).extend.term (half E i p)).eval b = part E (before E (readings E i b)) p := by
  rw [half,tag_eval,pack_eval,← Frames.sub_term,eval_sub,old_eq]
  rfl

theorem read_marker (i : Bool) (b : Field H I → (P).Ty) :
    readings E i b (.inr true) = marker E i (before E (readings E i b)) := by
  rw [readings,columns,tag_eval,read_half,read_half,marker]

theorem old_guard (i : Bool) (g : R.Var → (P).Ty) :
    Holds (D i) g ↔
      ∃ b, (fun v => ((F).term (Fixed.K E i v)).eval b) = g := by
  rw [Padding.rows,unpack_premise _ _ (B).pad_keeps]
  have slot (s : R.Slot) :
      ((F).term (Branching.rhs E.plan i s)).eval g =
        ((F).term (Fixed.K E i (.inr s))).eval (fun x => g (.inl x)) := by
    unfold Branching.rhs
    rw [← Fixed.subst_open]
    exact Fixed.read_sub F _ _ _
  simp only [slot]
  constructor
  · intro h
    refine ⟨fun c => g (.inl c),?_⟩
    funext x
    cases x with
    | inl c => rfl
    | inr s => exact (h s).symm
  · rintro ⟨b,rfl⟩ s
    rfl

theorem guard (i : Bool) (g : Public R → (P).Ty) :
    Pre E i g ↔ ∃ b, readings E i b = g := by
  rw [Pre,old_guard]
  constructor
  · rintro ⟨⟨b,e⟩,k⟩
    let ρ : Field H I → (P).Ty := Sum.elim b (fun _ => g (.inr false))
    have old : before E (readings E i ρ) = before E g := by
      funext x
      rw [read_old]
      exact congrFun e x
    refine ⟨ρ,?_⟩
    funext v
    rcases v with v|(_|_)
    · exact congrFun old v
    · rfl
    · rw [read_marker,old,k]
  · rintro ⟨b,rfl⟩
    exact ⟨⟨fun y => b (.inl y),funext fun x => (read_old _ _ _ _).symm⟩,
      read_marker _ _ _⟩

theorem use (i : Bool) (b : Field H I → (P).Ty) :
    inst (Restricted.use P i) b ↔ Post E i (readings E i b) := by
  constructor
  · rintro ⟨c,h⟩
    exact ⟨c (.inr ()),(h (.inr ())).trans (tag_eval _ _ _ _ _)⟩
  · rintro ⟨u,e⟩
    refine ⟨Sum.elim (fun x => b (.inl x)) (fun _ => u),?_⟩
    rintro (x|_)
    · rfl
    · exact e.trans (tag_eval (Y := Field H I) P i (hole (.inr ())) (hole (.inr ()))
        (Sum.elim (fun x => b (.inl x)) (fun _ => u))).symm

end JCA.Restricted.Separate
