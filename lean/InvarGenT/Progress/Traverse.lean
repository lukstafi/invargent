import InvarGenT.Progress.Screen
import InvarGenT.Indexed.Link

namespace InvarGenT.Progress.Screen
open Indexed View

variable (ds : List Decl) (labels : List Nat)

def checkCode : Code → Bool
  | .var .. | .number .. | .reject => true
  | .construct _ _ xs => everyArm fun i => checkCode (xs i)
  | .app _ f a | .letIn _ _ f a => checkCode f && checkCode a
  | .abs arms m guards e =>
    (Cases.mk arms m guards).check ds labels (fun i => (e i).erase) &&
      everyArm fun i => checkCode (e i)
  | .assertLe _ _ b | .supply _ _ b | .hide _ b => checkCode b
  | .assertEq _ a b c => checkCode a && checkCode b && checkCode c
  | .openAt a _ rhs b =>
    (Cases.opening a).check ds labels (fun _ => b.erase) && checkCode rhs && checkCode b

theorem number_ok (P : Coverage) (v : Number) : P.total v.erase := by
  induction v with
  | ref | lit => trivial
  | add _ _ l r => exact ⟨l,r⟩
  | scale _ _ ih => exact ih

theorem code_ok {e} (h : checkCode ds labels e) :
    (criterion ds labels).total e.erase := by
  induction e with
  | var | reject => trivial
  | number v => exact number_ok _ v
  | construct d args xs ih => exact fun i => ih i (every_iff.mp h i)
  | app _ _ _ l r =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    exact ⟨l a,r b⟩
  | abs arms m guards body ih =>
    obtain ⟨ok,all⟩ := (Bool.and_eq_true ..).mp h
    exact ⟨Cases.check_ok _ _ _ ok,fun i =>
      ⟨fun _ => number_ok _ _,fun _ => number_ok _ _,ih i (every_iff.mp all i)⟩⟩
  | assertLe _ _ _ ih => exact ⟨number_ok _ _,number_ok _ _,ih h⟩
  | supply _ _ _ ih | hide _ _ ih => exact ih h
  | assertEq _ _ _ _ l r b =>
    simp only [checkCode,Bool.and_eq_true] at h
    exact ⟨l h.1.1,r h.1.2,b h.2⟩
  | letIn _ _ _ _ l r =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    exact ⟨fun _ _ => ⟨0,fun _ _ => (Matrix.opening_iff ..).mpr ⟨_,.bind⟩⟩,l a,r b⟩
  | openAt _ _ _ _ l r =>
    simp only [checkCode,Bool.and_eq_true] at h
    exact ⟨Cases.open_ok _ _ h.1.1,l h.1.2,r h.2⟩

def checkAll (defs : List Definition) (e : Code) :=
  defs.all (fun d => checkCode ds labels d.body) && checkCode ds labels e

theorem all_ok {defs e} (h : checkAll ds labels defs e) :
    (criterion ds labels).total (link defs e) := by
  induction defs with
  | nil => exact code_ok _ _ ((Bool.and_eq_true ..).mp h).2
  | cons d rest ih =>
    simp only [checkAll,List.all_cons,Bool.and_eq_true] at h
    exact ⟨code_ok _ _ h.1.1,ih ((Bool.and_eq_true ..).mpr ⟨h.1.2,h.2⟩)⟩

def screen (j : Job) (solve : Solver) (n : Nat) :=
  checkAll j.signature (result solve n j.signature) j.defs j.main

theorem screen_ok {j : Job} {solve : Solver} {n} (h : screen j solve n) :
    Coverage.total ⟨declared j.signature,j.inv solve n⟩ j.program := all_ok _ _ h

end InvarGenT.Progress.Screen
