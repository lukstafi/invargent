import InvarGenT.Progress.Cases
import InvarGenT.Progress.Coverage

namespace InvarGenT.Progress.Screen
open Indexed

def criterion (ds : List Decl) (labels : List Nat) : Coverage :=
  ⟨declared ds,invariant labels⟩

def someArm {n} (test : Fin n → Bool) := (List.ofFn test).any id

theorem some_iff {n} {test : Fin n → Bool} : someArm test ↔ ∃ i, test i := by
  simp [someArm,List.mem_ofFn]

def everyArm {n} (test : Fin n → Bool) := (List.ofFn test).all id

theorem every_iff {n} {test : Fin n → Bool} : everyArm test ↔ ∀ i, test i := by
  simp [everyArm,List.mem_ofFn]

def positive : Expr → Bool
  | .reject => false
  | _ => true

namespace Cases
variable (c : Cases) (ds : List Decl) (labels : List Nat)

def tagged (e : Fin c.n → Expr) (i : Fin c.n) : Bool :=
  match c.arms i with
  | .unpack d _ => positive (e i) && c.family ds labels d.tag
  | _ => false

/-- A positive constructor arm fixes the datatype. The check for that
    family must inspect every declaration with its tag. -/
def check (e : Fin c.n → Expr) :=
  verify [] (c.rows .any) ||
    (someArm c.needs && verify [] (c.rows .integer)) ||
    someArm (c.tagged ds labels e)

theorem check_ok {e} (ok : c.check ds labels e) :
    (criterion ds labels).clauses c.matrix e := by
  intro t fits numeric
  rcases (Bool.or_eq_true ..).mp ok with easy|family
  · rcases (Bool.or_eq_true ..).mp easy with fallback|read
    · exact ⟨_,c.fallback fallback⟩
    · obtain ⟨used,all⟩ := (Bool.and_eq_true ..).mp read
      obtain ⟨i,h⟩ := some_iff.mp used
      obtain ⟨n,rfl⟩ := numeric (c.needs_sound h)
      exact ⟨_,c.integer all n⟩
  · obtain ⟨i,test⟩ := some_iff.mp family
    rw [tagged] at test
    split at test
    · rename_i d fields eq
      obtain ⟨yes,ok⟩ := (Bool.and_eq_true ..).mp test
      rcases fits i with bad|fit
      · rw [bad] at yes
        contradiction
      · change (c.arms i).erase.Fits t at fit
        rw [eq] at fit
        cases fit with
        | ctor n => exact ⟨_,c.family_sound ok n⟩
    · contradiction

def opening (arm : Arm) : Cases :=
  ⟨(fun _ : Fin 1 => arm),fun _ => 0,fun _ => Fin.elim0⟩

theorem open_ok {arm : Arm} {body}
    (ok : (opening arm).check ds labels fun _ => body) :
    (criterion ds labels).binding arm.erase body := by
  intro t fit
  obtain ⟨d,covered⟩ := check_ok _ _ _ ok t (fun _ => fit)
    (fun ⟨_,_,j,_⟩ => Fin.elim0 j)
  refine ⟨d,fun a h => ?_⟩
  obtain ⟨_,_,cap,_⟩ := covered a h
  exact (Matrix.opening_iff ..).mpr ⟨_,cap⟩

end Cases
end InvarGenT.Progress.Screen
