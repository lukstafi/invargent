import JCA.Chains.Input
import JCA.RationalSearch.Merge

namespace JCA.RigidBits.Congruence
open Chains RationalSearch.Merge
variable {C : Type} (H : List (Hyp C)) (extra : List (Data C))

/-- Add any requested observations to the finite subterm roster. -/
def roots := H.flatMap (fun e => [e.1,e.2]) ++ extra
def support := (roots H extra).flatMap subterms
abbrev State := Fin (support H extra).length

theorem covered (x : Data C) (m : x ∈ extra) : x ∈ support H extra :=
  List.mem_flatMap.mpr ⟨x,List.mem_append_right _ m,subterms_mem x⟩

theorem given (p : Hyp C) (m : p ∈ H) :
    p.1 ∈ support H extra ∧ p.2 ∈ support H extra := by
  have member (x : Data C) (h : x ∈ [p.1,p.2]) : x ∈ support H extra :=
    List.mem_flatMap.mpr ⟨x,List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,m,h⟩),subterms_mem x⟩
  exact ⟨member _ (.head _),member _ (.tail _ (.head _))⟩

theorem closed : ClosedList (support H extra) := closed_forest _

def rel : Setoid (Data C) := ⟨Equates H,.refl,.symm,.trans⟩

def repr (t : Data C) := Quotient.mk (rel H) t

theorem same {x y : Data C} : repr H x = repr H y ↔ Equates H x y :=
  ⟨fun e => Quotient.exact e,fun h => Quotient.sound (s := rel H) h⟩

variable [DecidableEq C]

def code (t : Data C) (m : t ∈ support H extra) : State H extra :=
  ⟨_,List.idxOf_lt_length m⟩

def label (i : State H extra) := repr H ((support H extra).get i)

theorem label_code (t : Data C) (m : t ∈ support H extra) :
    label H extra (code H extra t m) = repr H t :=
  congrArg (repr H) (RationalSearch.recover m)

abbrev Classes := Table (support H extra).length

def find (T : Classes H extra) (x : Data C) :=
  if m : x ∈ support H extra then some (T (code H extra x m)) else none

abbrev Form := C ⊕ Option (State H extra) × Option (State H extra)

def form (T : Classes H extra) : Data C → Form H extra
  | .leaf c => .inl c
  | .fork l r => .inr (find H extra T l,find H extra T r)

theorem sound_pair {T : Classes H extra} (ok : Respects (label H extra) T)
    {a b : Data C} (ma : a ∈ support H extra) (mb : b ∈ support H extra)
    (eq : find H extra T a = find H extra T b) : Equates H a b := by
  rw [find,dif_pos ma,find,dif_pos mb] at eq
  rw [← same,← label_code H extra a ma,← label_code H extra b mb,
    ← ok,← ok (code H extra b mb),Option.some.inj eq]

theorem sound_form {T : Classes H extra} (ok : Respects (label H extra) T)
    {a b : Data C} (ma : a ∈ support H extra) (mb : b ∈ support H extra)
    (eq : form H extra T a = form H extra T b) : Equates H a b := by
  cases a <;> cases b <;> simp only [form,Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at eq
  · subst_vars; exact .refl _
  · contradiction
  · contradiction
  · have l := closed H extra _ _ ma
    have r := closed H extra _ _ mb
    exact .fork (sound_pair H extra ok l.1 r.1 eq.1) (sound_pair H extra ok l.2 r.2 eq.2)

end JCA.RigidBits.Congruence
