import JCA.Decision.One

namespace JCA.Decision.Finite
open Pattern Certificate

variable {S H : Type} {rank : S → Nat} {n : Nat}
  (U : Fin n → Prop) (P : Fin n → Pattern rank H)

/-- Replace every used parameter with one of k names. Keep unused
    parameters outside the resulting pattern. -/
theorem number (A : Alphabet rank) (fresh : Fresh U P) :
    ∃ k, ∃ Q : Fin n → Term rank k, inst Q = inst P ∧ Fresh U Q ∧
      ∀ i, Within k (Q i) := by
  classical
  let xs := (names n).flatMap fun i => (P i).vars
  let ds := List.ofFn fun i => ((P i).eval (fun _ => A.base)).depth
  let k := xs.length + ds.foldr max 0 + 1
  let tag := fun x : H =>
    if h : ∃ j : Fin xs.length, xs[j] = x then
      (⟨h.choose.val,by unfold k; have := h.choose.isLt; omega⟩ : Fin k)
    else ⟨0,by unfold k; omega⟩
  let Q := fun i => (P i).sub (fun x => hole (tag x))
  let read := fun (ρ : H → Tree rank) (j : Fin k) =>
    if h : j.val < xs.length then ρ xs[j.val] else A.base
  have recover (ρ : H → Tree rank) (i) : (Q i).eval (read ρ) = (P i).eval ρ := by
    unfold Q
    rw [eval_sub]
    apply congr_eval
    intro x occ
    have mem : x ∈ xs := List.mem_flatMap.mpr ⟨i,mem_names i,(mem_vars ..).mpr occ⟩
    have present : ∃ j : Fin xs.length, xs[j] = x := by
      obtain ⟨j,lt,h⟩ := List.mem_iff_getElem.mp mem
      exact ⟨⟨j,lt⟩,h⟩
    simp only [eval,tag,dif_pos present,read,dif_pos present.choose.isLt]
    exact congrArg ρ present.choose_spec
  have same : inst Q = inst P := by
    funext g
    apply propext
    constructor
    · rintro ⟨t,eq⟩
      refine ⟨fun x => t (tag x),?_⟩
      intro i
      simpa only [Q,eval_sub,eval] using eq i
    · rintro ⟨ρ,eq⟩
      exact ⟨read ρ,fun i => (eq i).trans (recover _ _).symm⟩
  refine ⟨k,Q,same,?_,?_⟩
  · apply (presentation_criterion U Q A).2.mp
    obtain ⟨play,legal,yes⟩ := (presentation_criterion U P A).2.mpr fresh
    exact ⟨play,legal,fun g => (show inst Q (play g) by rw [same]; exact yes g)⟩
  · intro i
    apply within_eval (η := read (fun _ => A.base))
    rw [recover (fun _ => A.base) i]
    have le : ((P i).eval (fun _ => A.base)).depth ≤ ds.foldr max 0 :=
      le_max (List.mem_ofFn.mpr ⟨i,rfl⟩)
    unfold k
    omega

variable [DecidablePred U] [DecidableEq H]

def scope : Bool :=
  (names n).all fun i =>
    if U i then
      match P i with
      | .node .. => false
      | .hole p => (names n).all fun j => decide (j < i → p ∉ (P j).vars)
    else true

theorem scope_iff : scope U P = true ↔ Fresh U P := by
  simp only [scope,List.all_eq_true,mem_names,forall_const,Fresh]
  constructor
  · intro each i ui
    have h := each i
    rw [if_pos ui] at h
    cases e : P i with
    | node => rw [e] at h; contradiction
    | hole p =>
      rw [e] at h
      exact ⟨p,rfl,fun j lt occ =>
        (of_decide_eq_true (List.all_eq_true.mp h j (mem_names j))) lt ((mem_vars ..).mpr occ)⟩
  · intro ok i
    split
    · rename_i hi
      obtain ⟨p,eq,before⟩ := ok i hi
      rw [eq]
      exact List.all_eq_true.mpr fun j _ => decide_eq_true fun lt m => before _ lt ((mem_vars ..).mp m)
    · rfl

variable [DecidableEq S]
attribute [local instance] termEq

def link (p : H) : Pattern rank (Fin n ⊕ H) :=
  match (names n).find? fun i => decide (U i ∧ P i = hole p) with
  | some i => hole (.inl i)
  | none => hole (.inr p)

def emit := equations (names n) (fun i => (P i).sub (link U P))

omit [DecidablePred U] [DecidableEq H] [DecidableEq S] in
theorem unique (fresh : Fresh U P) {p : H} {i j} (a : U i ∧ P i = hole p)
    (b : U j ∧ P j = hole p) : i = j := by
  have no {x y} (first : U x ∧ P x = hole p) (second : U y ∧ P y = hole p) (lt : x < y) :
      False := by
    obtain ⟨q,eq,before⟩ := fresh y second.1
    exact before x lt (by rw [first.2,hole.inj (eq.symm.trans second.2)]; exact rfl)
  have left : ¬ i < j := no a b
  have right : ¬ j < i := no b a
  omega

theorem link_eq (fresh : Fresh U P) : link U P = expose U P := by
  funext p
  unfold link expose
  split
  · rename_i i hit
    have d := List.find?_some hit
    have ok : U i ∧ P i = hole p := of_decide_eq_true d
    have own : ∃ j, U j ∧ P j = hole p := ⟨i,ok⟩
    rw [dif_pos own,unique U P fresh ok own.choose_spec]
  · rename_i miss
    have no : ¬ ∃ j, U j ∧ P j = hole p := by
      rintro ⟨j,ok⟩
      exact List.find?_eq_none.mp miss j (mem_names j) (decide_eq_true ok)
    rw [dif_neg no]

theorem emit_eq (fresh : Fresh U P) : emit U P = presentation U P := by
  rw [emit,link_eq U P fresh]; rfl

end JCA.Decision.Finite
