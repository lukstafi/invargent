import JCA.RigidBits.Saturate

namespace JCA.RigidBits.Congruence
open Chains
variable {C : Type} [DecidableEq C] (H : List (Hyp C)) (extra : List (Data C))

/-- An algebra on the saturated classes plus an outside value.
    Unknown contexts never need to create additional states. -/
def applyForm (f : Form H extra) : Option (State H extra) :=
  let xs := (support H extra).attach
  (xs.find? fun p => decide (form H extra (classes H extra) p.val = f)).map
    fun p => idOf H extra p.val p.property

def eval : Data C → Option (State H extra)
  | .leaf c => applyForm H extra (.inl c)
  | .fork l r => applyForm H extra (.inr (eval l,eval r))

theorem apply_form (t : Data C) (m : t ∈ support H extra) :
    applyForm H extra (form H extra (classes H extra) t) = some (idOf H extra t m) := by
  unfold applyForm
  dsimp only
  cases h : List.find? _ _ with
  | none =>
    exact (List.find?_eq_none.mp h ⟨t,m⟩ (List.mem_attach _ _) (decide_eq_true rfl)).elim
  | some p =>
    have eq := List.find?_some h
    exact congrArg some (implied H extra (m := p.property) (of_decide_eq_true eq))

theorem eval_id (t : Data C) (m : t ∈ support H extra) :
    eval H extra t = some (idOf H extra t m) := by
  induction t with
  | leaf => exact apply_form H extra _ m
  | fork l r ih jh =>
    obtain ⟨a,b⟩ := closed H extra _ _ m
    rw [eval,ih a,jh b,← apply_form H extra _ m,form,find,dif_pos a,find,dif_pos b]
    rfl

/-- Every equation provable in the full, infinite term algebra
    holds in this finite algebra, even if intermediate terms are
    not among the written subterms. -/
theorem respects {x y : Data C} (h : Equates H x y) : eval H extra x = eval H extra y := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | hyp p m =>
    obtain ⟨a,b⟩ := given H extra p m
    rw [eval_id H extra p.1 a,eval_id H extra p.2 b,merged H extra m]
  | fork _ _ ih jh => rw [eval,eval,ih,jh]

theorem complete {x y : Data C} {mx : x ∈ support H extra} {my : y ∈ support H extra}
    (h : Equates H x y) : idOf H extra x mx = idOf H extra y my := by
  have eq := respects H extra h
  rwa [eval_id H extra x mx,eval_id H extra y my,Option.some.injEq] at eq

def check (x y : Data C) : Bool :=
  let t := classes H [x,y]
  let i := code H [x,y] x (covered H _ _ (.head _))
  let j := code H [x,y] y (covered H _ _ (.tail _ (.head _)))
  decide (t i = t j)

theorem check_iff (x y : Data C) : check H x y = true ↔ Equates H x y := by
  unfold check
  simp only [decide_eq_true_eq]
  exact ⟨sound_id H [x,y],complete H [x,y]⟩

end JCA.RigidBits.Congruence
