import JCA.Designated.Information

namespace JCA.Designated.Information
open Pattern

variable {S X : Type} {rank : S → Nat} [DecidableEq S] [DecidableEq X]
  (I : Information X) [DecidablePred I.source] [DecidableRel I.sees]
  (names : List X) (base : Tree rank)

attribute [local instance] Decision.termEq

def allowed (G : X → Pattern rank X) : Bool :=
  names.all fun x =>
    if I.source x then decide (G x = hole x)
    else (G x).vars.all fun y => decide (I.source y ∧ I.sees x y)

theorem allowed_iff (all : ∀ x, x ∈ names) (G : X → Pattern rank X) :
    I.allowed names G ↔ I.Strategy G := by
  unfold allowed
  rw [List.all_eq_true]
  constructor
  · intro h
    constructor
    · intro x hx
      simpa [hx] using h x (all x)
    · intro x hx y occ
      have test := h x (all x)
      rw [if_neg hx,List.all_eq_true] at test
      exact of_decide_eq_true (test _ ((mem_vars ..).mpr occ))
  · intro h x _
    split
    · rename_i s; exact decide_eq_true (h.1 x s)
    · rename_i s
      exact List.all_eq_true.mpr fun y m => decide_eq_true (h.2 x s y ((mem_vars ..).mp m))

variable (P : X → Pattern rank X)

def link (p : X) : Pattern rank X :=
  match names.find? fun i => decide (I.source i ∧ P i = hole p) with
  | some i => hole i
  | none => lift base

def realizeAt (x : X) := (P x).sub (I.link names base P)

omit [DecidableRel I.sees] in
theorem realized (all : ∀ x, x ∈ names) (scope : I.Scope P) :
    I.Strategy (I.realizeAt names base P) := by
  constructor
  · intro x hx
    obtain ⟨p,e,unique,_⟩ := scope x hx
    rw [realizeAt,e,sub,link]
    split
    · rename_i i hit
      have test := List.find?_some hit
      obtain ⟨s,e⟩ := of_decide_eq_true test
      exact congrArg hole (unique i s e).symm
    · rename_i miss
      exact (List.find?_eq_none.mp miss x (all _) (decide_eq_true ⟨hx,e⟩)).elim
  · intro x hx y occ
    obtain ⟨p,o,h⟩ := (occurs_sub ..).mp occ
    unfold link at h
    split at h
    · rename_i i hit
      have test := List.find?_some hit
      obtain ⟨s,e⟩ := of_decide_eq_true test
      cases (show y = i from h)
      obtain ⟨q,e',_,allowed⟩ := scope _ s
      cases hole.inj (e.symm.trans e')
      exact ⟨s,allowed x hx o⟩
    · exact (no_lift _ _ h).elim

variable (E : Constraint rank X)

def solve : Option (X → Pattern rank X) :=
  (Decision.unify E).bind fun μ =>
    let G := I.realizeAt names base μ
    if I.allowed names G then some G else none

theorem solve_sound (all : ∀ x, x ∈ names) {G} (yes : I.solve names base E = some G) :
    I.Strategy G ∧ Unifies E G := by
  unfold solve at yes
  obtain ⟨μ,h,v⟩ := Option.bind_eq_some.mp yes
  simp only at v
  split at v
  · rename_i ok
    cases v
    refine ⟨(allowed_iff I names all _).mp ok,?_⟩
    intro e mem
    unfold realizeAt
    rw [← sub_sub,← sub_sub,(Decision.unify_mgu h).unifies e mem]
  · contradiction

theorem solve_iff (all : ∀ x, x ∈ names) (A : Alphabet rank) :
    (I.solve names base E).isSome ↔ I.Wins E := by
  constructor
  · intro h
    obtain ⟨_,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨s,w⟩ := solve_sound I names base E all e
    exact realize s w
  · intro h
    obtain ⟨play,legal,win⟩ := h
    have sat := (Decision.unify_iff base E).mpr ⟨_,win (fun _ => base)⟩
    obtain ⟨μ,e⟩ := Option.isSome_iff_exists.mp sat
    have scope := necessary A (Decision.unify_mgu e) (I := I) ⟨play,legal,win⟩
    have ok := (allowed_iff I names all _).mpr (realized I names base μ all scope)
    simp [solve,e,ok]

end JCA.Designated.Information
