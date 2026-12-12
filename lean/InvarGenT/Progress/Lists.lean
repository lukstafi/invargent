import InvarGenT.Progress.Complete
import InvarGenT.Indexed.Guarantee

namespace InvarGenT.Progress.Lists
open Runtime Indexed Indexed.Append

/-- For this program only, arity distinguishes Nil from Cons.
    The curried return clauses differ by the head of their bodies. -/
def code : Expr → Nat
  | .abs (n := 2) .. => 0
  | .abs (n := 1) _ _ _ _ e =>
    match e 0 with
    | .var _ => 1
    | _ => 2
  | _ => 3

def afterNil := (receive (.var 3 [])).erase
def afterCons := (receive step).erase

def dict : Table where
  tag k := k.arity
  code := code
  blockAt
    | 0 => some nil.ctor
    | 2 => some cons.ctor
    | _ => none
  fnAt
    | 0 => some body.erase
    | 1 => some afterNil
    | 2 => some afterCons
    | _ => none

def machine := dict.machine noCalls

theorem nil_ok : dict.scope.ctor nil.ctor := rfl
theorem cons_ok : dict.scope.ctor cons.ctor := rfl

theorem nil_fn : dict.scope.admits afterNil :=
  ⟨rfl,fun _ => ⟨trivial,fun i => Fin.elim0 i,fun i => Fin.elim0 i,trivial⟩⟩

theorem cons_fn : dict.scope.admits afterCons := by
  refine ⟨rfl,fun _ => ⟨trivial,fun i => Fin.elim0 i,fun i => Fin.elim0 i,
    cons_ok,fun i => ?_⟩⟩
  change dict.scope.admits (if i.val = 0 then Code.var 1 [] else call).erase
  split
  · trivial
  · exact ⟨⟨trivial,trivial⟩,trivial⟩

theorem main_fn : dict.scope.admits body.erase := by
  refine ⟨rfl,fun i => ⟨?_,fun j => Fin.elim0 j,fun j => Fin.elim0 j,?_⟩⟩
  · simp only [body,Code.erase]
    split
    · exact ⟨nil_ok,fun j => Fin.elim0 j⟩
    · exact ⟨cons_ok,fun _ => trivial⟩
  · simp only [body,Code.erase]
    split
    · exact nil_fn
    · exact cons_fn

theorem closed : dict.Closed where
  blocks := by
    intro i k h
    match i with
    | 0 | 2 => cases h; rfl
    | 1 | _+3 => contradiction
  functions := by
    intro i e h
    match i with
    | 0 => cases h; exact main_fn
    | 1 => cases h; exact nil_fn
    | 2 => cases h; exact cons_fn
    | _+3 => contradiction

theorem mem : machine.Storage dict.scope := Table.storage dict closed noCalls

theorem inventory (a b : Int) : dict.scope.admits (job a b).program :=
  ⟨trivial,main_fn,⟨trivial,trivial⟩,trivial⟩

theorem known (k : Ctor) : dict.scope.ctor k ↔ k = nil.ctor ∨ k = cons.ctor := by
  constructor
  · intro h
    change dict.blockAt k.arity = some k at h
    generalize k.arity = n at h
    match n with
    | 0 => exact .inl (Option.some.inj h.symm)
    | 2 => exact .inr (Option.some.inj h.symm)
    | 1 | _+3 => contradiction
  · rintro (rfl|rfl)
    · exact nil_ok
    · exact cons_ok

theorem coverage : Covered machine.heap (declared signature) := by
  intro v k fields eq
  rcases (known k).mp (mem.known v k fields eq) with rfl|rfl
  · exact ⟨nil,by simp [signature],rfl⟩
  · exact ⟨cons,by simp [signature],rfl⟩

theorem services : machine.Services .single (invariant [0]) noExternals where
  accurate := by simpa only [inferred] using
    (Indexed.accurate (ext := noExternals) Linear.trusted 0 coverage)
  contract _ _ _ _ _ bad := bad.elim
  available _ _ _ _ bad := bad.elim

end InvarGenT.Progress.Lists
