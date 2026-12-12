import JCA.LocalSlots.Merge
import JCA.Restricted.Synthesis

namespace JCA.LocalSlots.Linear
open Programs Pattern Branching Restricted

variable {S X H B : Type} {r : S → Nat} (P : Program r X) {d : Nat}

theorem cut_sub {f : H → Pattern r X} {g : H → Pattern r B}
    (h : ∀ z, Cut (f z) (g z)) (p : Pattern r H) : Cut (p.sub f) (p.sub g) := by
  induction p with
  | hole z => exact h z
  | node _ _ ih => exact .node _ ih

theorem cut_save {p : P.Term H} {q : P.Term B} (h : Cut p q) :
    Cut ((save P).term p) ((save P).term q) := by
  induction h with
  | leaf => exact .leaf ..
  | node s _ ih => exact cut_sub ih ((save P).frame s)

theorem save_extend (p : Pattern r H) :
    (save P).term (P.extend.term p) = (Packet.includeOld r).term p := by
  induction p with
  | hole => rfl
  | node s f ih =>
    simp only [Program.extend,save,Packet.includeOld,Frames.term,sub] at *
    exact congrArg _ (funext ih)

theorem height_old (p : Pattern r H) :
    Decision.height ((Packet.includeOld r).term p) = Decision.height p := by
  induction p with
  | hole => rfl
  | node s f ih =>
    simp only [Packet.includeOld,Frames.term,sub,Decision.height] at *
    simp only [ih]
    rfl

variable [DecidableEq S]

theorem overlay_old (a : Pattern r H) (b : Pattern r B) :
    overlay (P.extend.term a) (P.extend.term b) = P.extend.term (overlay a b) := by
  induction a generalizing b with
  | hole x =>
    rw [Frames.term,overlay,overlay,Restricted.erase,Restricted.erase,← Frames.sub_term]
    rfl
  | node s f ih =>
    cases b with
    | hole y =>
      simp only [Program.extend,Frames.term,sub,overlay,Restricted.erase]
      exact congrArg _ (funext fun j => Frames.sub_term P.extend (f j) (fun _ => hole ()))
    | node t g =>
      by_cases e : t = s
      · subst t
        simp only [Program.extend,Frames.term,sub,overlay,dif_pos rfl] at *
        exact congrArg _ (funext fun j => ih j (g j))
      · have ne : Symbol.original t ≠ Symbol.original s := fun h => e (Symbol.original.inj h)
        simp only [Program.extend,Frames.term,sub,overlay,dif_neg e,dif_neg ne,Restricted.erase]
        exact congrArg _ (funext fun j => Frames.sub_term P.extend (f j) (fun _ => hole ()))

theorem overlay_le (a : Pattern r H) (b : Pattern r B) :
    Decision.height (overlay a b) ≤ max (Decision.height a) (Decision.height b) := by
  induction a generalizing b with
  | hole x =>
    rw [overlay,Restricted.erase,Wide.rename_height]
    exact Nat.le_max_right ..
  | node s f ih =>
    cases b with
    | hole y =>
      rw [overlay,Restricted.erase,Wide.rename_height]
      exact Nat.le_max_left ..
    | node t g =>
      by_cases e : t = s
      · subst t
        rw [overlay,dif_pos rfl]
        simp only [Decision.height,Nat.succ_max_succ,Nat.succ_le_succ_iff]
        apply max_le
        intro _ m
        obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
        exact Nat.le_trans (ih j (g j)) (Nat.max_le.mpr
          ⟨Nat.le_trans (le_max (List.mem_ofFn.mpr ⟨_,rfl⟩)) (Nat.le_max_left ..),
            Nat.le_trans (le_max (List.mem_ofFn.mpr ⟨_,rfl⟩)) (Nat.le_max_right ..)⟩)
      · rw [overlay,dif_neg e,Restricted.erase,Wide.rename_height]
        exact Nat.le_max_left ..

theorem cut_bound (ht : Bounded P d) (x : X) {p : P.Term H} (h : Cut p (mask P x)) :
    Decision.height ((save P).term p) ≤ d+d := by
  apply Nat.le_trans (Cut.lower (cut_save P h))
  have eq (i : Bool) : good P i x = P.extend.term (combined P i x) :=
    Frames.sub_term ..
  rw [mask,eq,eq,overlay_old,save_extend,height_old]
  have small (i) : Decision.height (combined P i x) ≤ d+d :=
    Nat.le_trans (bound_sub _ _ (ht i).2) (Nat.add_le_add_right ((ht i).1 x) _)
  exact Nat.le_trans (overlay_le ..) (Nat.max_le.mpr ⟨small _,small _⟩)

end JCA.LocalSlots.Linear
