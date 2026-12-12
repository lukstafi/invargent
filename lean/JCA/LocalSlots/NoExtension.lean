import JCA.LocalSlots.OldSignature
import JCA.LocalSlots.Overlay

namespace JCA.LocalSlots.Old
open Programs Pattern Branching

variable {S T X H B G : Type} {r : S → Nat} {k : T → Nat}

private theorem thin {n : Nat} (rank : n ≤ 1) (f : Fin n → List X)
    (h : ∀ j, (f j).length ≤ 1) : (List.ofFn f).flatten.length ≤ 1 := by
  match n with
  | 0 => exact Nat.zero_le _
  | 1 => simpa [List.ofFn_succ] using h 0
  | n+2 => omega

variable (P : Program r X)

theorem short (unary : ∀ s, r s ≤ 1) (q : Pattern r H) :
    (P.extend.term q).vars.length ≤ 1 := by
  induction q with
  | hole => exact Nat.le_refl _
  | node s f ih => exact thin (unary s) _ ih

private theorem singles (l : List X) (h : l.length ≤ 1) : l.Nodup := by
  match l with
  | [] => exact List.nodup_nil
  | [_] => simp
  | _::_::_ => simp at h

theorem each (unary : ∀ s, r s ≤ 1) (xs : List B) (nd : xs.Nodup)
    (K : B → Pattern r H) (h : Apart K) :
    Restricted.Linear xs (fun z => P.extend.term (K z)) := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x l ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp nd
    rw [Restricted.Linear,List.flatMap_cons,List.Nodup,List.pairwise_append]
    refine ⟨singles _ (short P unary _),ih rest,?_⟩
    rintro y e _ m rfl
    obtain ⟨z,mz,f⟩ := List.mem_flatMap.mp m
    have eq := h x z y (P.extend.occurs_of_term ((mem_vars ..).mp e))
      (P.extend.occurs_of_term ((mem_vars ..).mp f))
    exact out (eq.symm ▸ mz)

theorem monadic (unary : ∀ s, r s ≤ 1) (sep : Restricted.NoCross P) :
    Restricted.Independent P := fun i =>
  ⟨each P unary _ P.xs.unique _ (sep i).1,each P unary _ (P.beta i).unique _ (sep i).2⟩

theorem cut (p : Pattern r B) {q : P.Term H}
    (h : Restricted.Cut q (P.extend.term p)) :
    ∃ a : Pattern r H, q = P.extend.term a := by
  induction p generalizing q with
  | hole x =>
    change Restricted.Cut q (hole x) at h
    cases h with
    | leaf z => exact ⟨hole z,rfl⟩
  | node s f ih =>
    change Restricted.Cut q (node (.original s) (fun j => P.extend.term (f j))) at h
    cases h with
    | leaf z => exact ⟨hole z,rfl⟩
    | node _ all =>
      have a j := ih j (all j)
      exact ⟨node s (fun j => (a j).choose),
        congrArg _ (funext fun j => (a j).choose_spec)⟩

theorem independent (base : Tree r) (lin : Restricted.Independent P) {q : X → P.Term H}
    (ok : Restricted.Accept P q) : ∃ w : X → Pattern r (Option H), Accept P w := by
  classical
  obtain ⟨p,yes,h⟩ := Restricted.shorten P lin ok
  have bind (x) : ∃ a : Pattern r (Option H), p x = P.extend.term a := by
    have same (i) : Restricted.good P i x = P.extend.term (combined P i x) := Frames.sub_term ..
    have valid := h x
    rw [Restricted.mask,same,same,Linear.overlay_old] at valid
    exact cut P _ valid
  refine ⟨fun x => (bind x).choose,reflect P base ?_⟩
  rw [show extend P (fun x => (bind x).choose) = p from
    funext fun x => (bind x).choose_spec.symm]
  exact yes

theorem leaf (t : Tree r) : ∃ s, r s = 0 := by
  induction t with
  | node s f ih =>
    by_cases e : r s = 0
    · exact ⟨s,e⟩
    · exact ih ⟨0,Nat.pos_of_ne_zero e⟩

/-- For separated declarations the arrow and new datatypes do not
    increase the set of typable programs. This holds at every depth. -/
theorem eliminate (base : Tree r) (sep : Restricted.NoCross P) {q : X → P.Term H}
    (ok : Restricted.Accept P q) : ∃ (Z : Type) (w : X → Pattern r Z), Accept P w := by
  by_cases unary : ∀ s, r s ≤ 1
  · obtain ⟨_,h⟩ := independent P base (monadic P unary sep) ok
    exact ⟨_,_,h⟩
  · obtain ⟨f,b⟩ := Classical.not_forall.mp unary
    obtain ⟨a,z⟩ := leaf base
    exact ⟨_,_,branching P ⟨a,f,z,Nat.lt_of_not_ge b⟩ ok⟩

theorem raw (A : Alphabet r) (syms : Roster S) (sep : Restricted.NoCross P) :
    (∃ (H : Type) (q : X → Pattern r H), Accept P q) ↔
      HasPrefixAnswer P.univ P.premise P.conclusion := by
  rw [Restricted.Equivalence.raw syms (fun _ _ => False) (fun _ => True),
    ← Restricted.exists_iff]
  exact ⟨fun ⟨_,_,ok⟩ => ⟨_,_,lift P A ok⟩,fun ⟨_,_,ok⟩ => eliminate P A.base sep ok⟩

end JCA.LocalSlots.Old
