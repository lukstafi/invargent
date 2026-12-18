import JCA.Designated.TrackQuestions

namespace JCA.Designated.Forbidden
open Branching

variable {S Z I : Type} {r : S → Nat} {k : Z → Nat} {d p : Nat}
    (F : Questions r d p I) (C : Frames r k)

def translate : Questions k d p I :=
  ⟨F.rows,F.all,fun i => C.term (F.L i),fun i => C.term (F.left i),fun i => C.term (F.right i)⟩

theorem mapped (h : Observed F) : Observed (translate F C) := by
  obtain ⟨x,w,h⟩ := h
  refine ⟨fun i => C.tree (x i),fun i => C.tree (w i),?_⟩
  intro i
  obtain ⟨b,q,l,r,e⟩ := h i
  have col : atRow (translate F C).L (fun i => C.tree (x i)) =
      fun j => C.tree (atRow F.L x j) := funext fun j => C.eval_term _ _
  refine ⟨C.term b,C.term q,?_⟩
  rw [col]
  simp only [translate,C.eval_term,l,r,e,and_self]

theorem retract (D : Frames k r) (back : ∀ b : Pattern r (Fin d), D.term (C.term b) = b) :
    Observed (translate F C) ↔ Observed F := by
  refine ⟨fun h => ?_,mapped F C⟩
  have eq : translate (translate F C) D = F := by cases F; simp [translate,back]
  exact eq ▸ mapped _ D h

end JCA.Designated.Forbidden

namespace JCA.Designated.Tracks
open JCA.Binary (Cover)
open Branching Forbidden

variable {S B X : Type} {r : S → Nat} {R : Bool → Rules r}

def enriched (R : Bool → Rules r) (B : Type) : Letter R B ⊕ Bool → Nat :=
  Sum.elim (native R B) JCA.Binary.Signature.arity

def extra : Padding (enriched R B) := ⟨.inr false,.inr true,rfl,Nat.le_refl _⟩

def includeRaw : Frames (native R B) (enriched R B) := ⟨fun s => .node (.inl s) .hole⟩

def forget : Frames (enriched R B) (native R B) where
  frame
    | .inl g => .node g .hole
    | .inr _ => .node (.inr .junk) Fin.elim0

theorem forget_include (b : Pattern (native R B) X) : forget.term (includeRaw.term b) = b := by
  induction b with
  | hole => rfl
  | node g args ih =>
    simp only [Frames.term,includeRaw,forget,Pattern.sub]
    exact congrArg _ (funext ih)

def enrichedCover (m : Cover (Marker R B)) (s : Cover S) (b : Cover B) :
    Cover (Letter R B ⊕ Bool) :=
  (m.sum (ordinary s b)).sum ⟨[false,true],by intro i; cases i <;> simp⟩

variable (root : Tree r) (rules : List (Tree r × Tree r)) (s : Cover S) (v : Cover X)
    (u t : Pattern r X)

theorem native_iff :
    Observed (questions (markers root rules s v) v root u t) ↔
      TwoCalls root (system rules) u t :=
  (observed_iff ..).trans (two_ask ..)

theorem stageA (rigid : Bool) (K priv : Mask (size (dim v) (width (markers root rules s v))))
    (mode : Rule) (subset : ∀ i, K i → T (dim v) (width (markers root rules s v)) i) :
    let F := questions (markers root rules s v) v root u t
    Instance extra (translate F includeRaw) rigid K priv mode (Forbidden.read (dim v) (width (markers root rules s v))) ↔
      ∃ d, Path (system rules) (u.eval d) (t.eval d) :=
  (guarded_iff _ _ _ _ _ _ subset).trans ((retract _ _ forget forget_include).trans
    ((native_iff ..).trans (two_calls root u t rules _ _ s.complete v.complete)))

end JCA.Designated.Tracks
