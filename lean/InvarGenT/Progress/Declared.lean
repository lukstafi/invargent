import InvarGenT.Progress.Traverse
import InvarGenT.Progress.Number

namespace InvarGenT.Progress.Screen
open Indexed Inventory

variable (ds : List Decl)

def present (d : Decl) := ds.any (same d)

def patterns : Arm → Bool
  | .unpack d _ => present ds d
  | _ => true

/-- A declaration in the syntax must be among those used in invariant
    inference. This is separate from the validity of a typing constraint. -/
def details : Code → Bool
  | .var .. | .number .. | .reject => true
  | .construct d _ xs => present ds d && everyArm fun i => details (xs i)
  | .app _ f a | .letIn _ _ f a => details f && details a
  | .abs arms _ _ e => everyArm fun i => patterns ds (arms i) && details (e i)
  | .assertLe _ _ b | .supply _ _ b | .hide _ b => details b
  | .assertEq _ a b c => details a && details b && details c
  | .openAt a _ rhs b => patterns ds a && details rhs && details b

def seen : Entry → Prop
  | .block k => declared ds k
  | .fn _ => True

def clean (e : Expr) := any.admits e ∧ ∀ x ∈ expr e, seen ds x

theorem present_ok {d} (hit : present ds d) : declared ds d.ctor := by
  obtain ⟨e,member,test⟩ := List.any_eq_true.mp hit
  exact ⟨e,member,congrArg Decl.ctor ((same_iff _ _).mp test).symm⟩

theorem patterns_ok {a} (h : patterns ds a) :
    any.pattern a.erase ∧ ∀ x ∈ pattern a.erase, seen ds x := by
  cases a with
  | bind | wild => simp [Arm.erase,Scope.pattern,pattern]
  | unpack d xs =>
    refine ⟨⟨trivial,fun _ => trivial⟩,?_⟩
    simp only [Arm.erase,Decl.pattern,pattern,List.forall_mem_cons,Inventory.each_iff,
      List.not_mem_nil,false_implies,implies_true,and_true]
    exact present_ok _ h

theorem number_clean (v : Number) : clean ds v.erase := by
  induction v with
  | ref | lit => simp [clean,Number.erase,Scope.admits,expr]
  | add _ _ l r =>
    simp only [clean,Number.erase,Scope.admits,expr,List.forall_mem_append]
    exact ⟨⟨l.1,r.1⟩,l.2,r.2⟩
  | scale _ _ ih => exact ih

theorem details_ok {e} (h : details ds e) : clean ds e.erase := by
  induction e with
  | var | reject => simp [clean,Code.erase,Scope.admits,expr]
  | number v => exact number_clean _ v
  | construct d args xs ih =>
    obtain ⟨ok,all⟩ := (Bool.and_eq_true ..).mp h
    simp only [clean,Code.erase,Scope.admits,expr,List.forall_mem_cons,Inventory.each_iff]
    exact ⟨⟨trivial,fun i => (ih i (every_iff.mp all i)).1⟩,present_ok _ ok,
      fun i => (ih i (every_iff.mp all i)).2⟩
  | app _ _ _ l r =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    simp only [clean,Code.erase,Scope.admits,expr,List.forall_mem_append]
    exact ⟨⟨(l a).1,(r b).1⟩,(l a).2,(r b).2⟩
  | abs arms m guards body ih =>
    rw [details,every_iff] at h
    simp only [Bool.and_eq_true] at h
    simp only [clean,Code.erase,Scope.admits,expr,List.forall_mem_cons,Inventory.each_iff,
      List.forall_mem_append]
    exact ⟨⟨trivial,fun i => ⟨(patterns_ok _ (h i).1).1,fun _ => (number_clean ds _).1,
        fun _ => (number_clean ds _).1,(ih i (h i).2).1⟩⟩,trivial,
      fun i => ⟨⟨⟨(patterns_ok _ (h i).1).2,fun _ => (number_clean ds _).2⟩,
        fun _ => (number_clean ds _).2⟩,(ih i (h i).2).2⟩⟩
  | assertLe _ _ _ ih =>
    simp only [clean,Code.erase,Scope.admits,expr,List.forall_mem_append]
    exact ⟨⟨(number_clean ds _).1,(number_clean ds _).1,(ih h).1⟩,
      ⟨(number_clean ds _).2,(number_clean ds _).2⟩,(ih h).2⟩
  | supply _ _ _ ih | hide _ _ ih => exact ih h
  | assertEq _ _ _ _ l r b =>
    simp only [details,Bool.and_eq_true] at h
    simp only [clean,Code.erase,Scope.admits,expr,List.forall_mem_append]
    exact ⟨⟨(l h.1.1).1,(r h.1.2).1,(b h.2).1⟩,⟨(l h.1.1).2,(r h.1.2).2⟩,(b h.2).2⟩
  | letIn _ _ _ _ l r =>
    obtain ⟨a,b⟩ := (Bool.and_eq_true ..).mp h
    simp only [clean,Code.erase,Scope.admits,expr,pattern,List.nil_append,List.forall_mem_append]
    exact ⟨⟨trivial,(l a).1,(r b).1⟩,(l a).2,(r b).2⟩
  | openAt _ _ _ _ l r =>
    simp only [details,Bool.and_eq_true] at h
    simp only [clean,Code.erase,Scope.admits,expr,List.forall_mem_append]
    exact ⟨⟨(patterns_ok _ h.1.1).1,(l h.1.2).1,(r h.2).1⟩,
      ⟨(patterns_ok _ h.1.1).2,(l h.1.2).2⟩,(r h.2).2⟩

end InvarGenT.Progress.Screen
