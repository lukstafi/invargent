import JCA.LocalSlots.Split

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S X Y H Z : Type} {r : S → Nat}

variable (P : Program r X)

def Hidden (i : Bool) (y : P.β i) := ∀ x, ¬ occurs y (P.K i x)

def Clear := ∀ i y, Hidden P i y → ∃ z, P.U i y = hole z

def bare : Pattern r H → Bool
  | hole _ => true
  | node .. => false

theorem bare_iff (p : Pattern r H) : bare p = true ↔ ∃ z, p = hole z := by
  cases p <;> simp [bare]

def clear [∀ i, DecidableEq (P.β i)] :=
  [false,true].all fun i => (P.beta i).items.all fun y =>
    (P.xs.items.all fun x => decide (y ∉ (P.K i x).vars)) == false || bare (P.U i y)

theorem clear_iff [∀ i, DecidableEq (P.β i)] : clear P = true ↔ Clear P := by
  simp only [clear,List.all_eq_true,(P.beta _).complete,forall_const,Bool.or_eq_true,
    beq_iff_eq,← Bool.not_eq_true,List.all_eq_true,P.xs.complete,decide_eq_true_eq,
    mem_vars,bare_iff]
  have eq (a b : Prop) : (¬ a ∨ b) ↔ (a → b) :=
    ⟨fun h ha => h.resolve_left (fun n => n ha),fun h => Classical.or_iff_not_imp_left.mpr
      (fun e => h (Classical.byContradiction e))⟩
  simp only [eq]
  simp [Clear,Hidden,Bool.forall_bool]

/-- A field index forgotten by K can always be reset to R, which
    cannot match the root of any term over the old signature. -/
theorem clear_of_accept {q : X → P.Term H} (ok : Restricted.Accept P q) : Clear P := by
  classical
  intro i y h
  obtain ⟨g,hq,b,hb⟩ := (ok i).1
  let d := fun z => if z = y then P.R else b z
  have eq : g = P.introIndices i d := by
    funext x
    apply (hb x).trans
    apply congr_eval
    intro z occ
    exact (if_neg (show z ≠ y from fun e =>
      h x (e ▸ P.extend.occurs_of_term occ))).symm
  obtain ⟨c,k⟩ := (ok i).2 g hq d eq
  have test := k y
  simp only [d,if_pos,Restricted.use] at test
  cases e : P.U i y with
  | hole z => exact ⟨z,rfl⟩
  | node s args =>
    rw [e] at test
    cases (Tree.node.inj test).1

theorem in_old {p : Pattern r H} {y : H} (o : occurs y p) :
    occurs y (P.extend.term p) := by
  induction p with
  | hole => exact o
  | node s args ih =>
    obtain ⟨j,h⟩ := o
    exact ⟨j,ih j h⟩

theorem accept (sep : Restricted.NoCross P) (h : Clear P)
    {q : X → P.Term H} (ok : Local P P q) : Restricted.Accept P q := by
  classical
  intro i
  constructor
  · obtain ⟨θ,m⟩ := (ok i).1
    exact ⟨_,⟨θ,fun _ => rfl⟩,(open_iff P P sep _ _).mp m⟩
  · rintro _ ⟨θ,e⟩ b rfl
    have same : ∀ x, Matches (Before P P i x) ((q x).eval θ) :=
      fun x => ⟨b,(e x).symm⟩
    obtain ⟨c,f⟩ := (after_iff P P sep _ _).mp ((ok i).2 θ same)
    apply (split P.R (apart_lift P.extend (sep i).2) b).mpr
    intro y
    by_cases unused : Hidden P i y
    · obtain ⟨z,k⟩ := h i y unused
      exact ⟨fun _ => b y,by rw [k]; rfl⟩
    · obtain ⟨x,occ⟩ := Classical.not_forall.mp unused
      have eq := (e x).trans (f x)
      rw [after_eval] at eq
      exact ⟨c,recover (in_old P (Classical.byContradiction occ)) eq⟩

end JCA.LocalSlots
