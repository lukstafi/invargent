import InvarGenT.Indexed.Facts

namespace InvarGenT.Indexed
open Symbolic SortModel

inductive Arm where
  | wild
  | bind (x : Name)
  | unpack (d : Decl) (fields : Fin d.arity → Name)

structure Opening where
  names : List Name
  premise : List Atom
  locals : Locals

namespace Arm

def erase : Arm → Pat
  | .wild => .wild
  | .bind x => .bind x
  | .unpack d fields => d.pattern fields

def openAt (s : TypeExpr) : Arm → Option Opening
  | .wild => some ⟨[],[],[]⟩
  | .bind x => some ⟨[],[],[(x,s)]⟩
  | .unpack d fields =>
    match s with
    | .data tag n =>
      if tag = d.tag then some ⟨d.names,.eq d.result n :: d.guard,d.bind fields⟩ else none
    | _ => none

theorem fits {s : TypeExpr} {a : Arm} {o : Opening}
    (eq : a.openAt s = some o) (ρ : Val) : Pat.Fits a.erase (s.eval ρ) := by
  cases a with
  | wild => exact .wild _
  | bind => exact .bind ..
  | unpack d ys =>
    cases s <;> simp [openAt] at eq
    obtain ⟨rfl,_⟩ := eq
    exact d.fits ys _

theorem impossible_arm {s : TypeExpr} {a : Arm} (eq : a.openAt s = none)
    (ρ : Val) (Δ : Bindings) : ¬Pat.Binds a.erase (s.eval ρ) Δ := by
  cases a with
  | wild | bind => contradiction
  | unpack d ys =>
    cases s <;> simp [openAt] at eq <;> intro ok <;> cases ok
    contradiction

/-- An opened arm reuses the same program-variable names, while its
    integer names are fresh for the scrutinee type. -/
theorem bindings {s : TypeExpr} {a : Arm} {o : Opening} (eq : a.openAt s = some o)
    (unread : apart o.names s.reads) (ρ : Val) (Δ : Bindings)
    (ok : Pat.Binds a.erase (s.eval ρ) Δ) :
    ∃ τ, allHold (update o.names ρ τ) o.premise ∧
      ground (update o.names ρ τ) o.locals = Δ := by
  cases a with
  | wild =>
    cases ok
    cases eq
    exact ⟨ρ,by simp [allHold],rfl⟩
  | bind x =>
    cases ok
    cases eq
    exact ⟨ρ,by simp [allHold],by simp [ground,update,write_id]⟩
  | unpack d ys =>
    cases s with
    | data tag n =>
      simp [openAt] at eq
      obtain ⟨rfl,rfl⟩ := eq
      obtain ⟨τ,same,guard,rfl⟩ := (d.bindings ys (n := val ρ n)).mp ok
      have unchanged : val (update d.names ρ τ) n = val ρ n := by
        apply Term.local_eval (M := integers)
        intro y m
        exact write_out _ _ (by simpa using (List.all_eq_true.mp unread y m))
      refine ⟨τ,?_,d.transport ys ρ τ⟩
      change allHold (update d.names ρ τ) (.eq d.result n :: d.guard)
      rw [allHold,List.forall_mem_cons]
      exact ⟨(d.within ρ τ).1.trans (same.trans unchanged.symm),
        (d.within ρ τ).2.1.mpr guard⟩
    | _ => contradiction

end Arm
end InvarGenT.Indexed
