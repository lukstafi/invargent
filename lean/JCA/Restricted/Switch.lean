import JCA.Restricted.OpenBox

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

namespace Spec
variable {A : Spec X Y} [DecidableEq X] [DecidableEq Y]

local notation "P" => A.program
local notation "T" => A.program.Ty

variable {Q : A.Public → A.program.Term H} (ok : A.Fits (inst Q))

def port (A : Spec X Y) (i : Bool) : A.Public := .inr (.inr i)

variable (A)
@[simp] theorem test (i : Bool) (u : A.Data → T) (t : T) :
    A.read i u t (A.port i) = t := by simp [read,port]

@[simp] theorem fixed (i : Bool) (u : A.Data → T) (t : T) :
    A.read i u t (A.port (!i)) = A.marker i u := by simp [read,port]

variable {A}
include ok

theorem bare (b : Bool) : ∃ x, Q (A.port b) = hole x := by
  have witness (i : Bool) : ∃ θ a, (Q (A.port b)).eval θ = A.key i a := by
    obtain ⟨u,t,h⟩ := (ok i).1
    obtain ⟨d,e⟩ := (ok i).2 _ _ h
    obtain ⟨θ,f⟩ := h
    refine ⟨θ,?_⟩
    rw [← f,port,read]
    split
    · exact ⟨_,e⟩
    · exact ⟨_,rfl⟩
  obtain ⟨_,_,a⟩ := witness false
  obtain ⟨_,_,d⟩ := witness true
  cases e : Q (A.port b) with
  | hole x => exact ⟨x,rfl⟩
  | node s args =>
    rw [e,eval] at a d
    cases (Tree.node.inj a).1.symm.trans (Tree.node.inj d).1

/-- A port is tested by one arm and filled by the *other*. Its value
    when filled contains every data and gate column. -/
theorem fresh {b : Bool} {x : H} (name : Q (A.port b) = hole x) (v : X ⊕ A.Gate) :
    ¬ occurs x (Q (A.atBase v)) := by
  obtain ⟨u,t,θ,e⟩ := (ok (!b)).1
  have eq : A.marker (!b) u = θ x := by
    have h := e (A.port (!(!b)))
    rw [fixed,Bool.not_not,name,eval] at h
    exact h
  have lt := A.protected_value (!b) u v
  rw [← A.read_base _ _ t,e,eq] at lt
  exact fun occ => Nat.not_le_of_gt lt (occurs_size occ θ)

theorem overwrite {b : Bool} {x : H} (name : Q (A.port b) = hole x)
    (θ : H → T) (t : T) :
    ∃ ρ, ρ x = t ∧ (∀ y, y ≠ x → ρ y = θ y) ∧
      ∀ v, (Q (A.atBase v)).eval ρ = (Q (A.atBase v)).eval θ := by
  classical
  let ρ y := if y = x then t else θ y
  have same (y) (h : y ≠ x) : ρ y = θ y := if_neg h
  refine ⟨ρ,if_pos rfl,same,fun v => congr_eval _ ?_⟩
  intro y e
  apply same
  rintro rfl
  exact fresh ok name v e

/-- If the ports used different parameters, the live test could be
    falsified by overwriting one parameter, preserving the opening. -/
theorem tied (i : Bool) : Q (A.port i) = Q (A.port (!i)) := by
  obtain ⟨x,h⟩ := bare ok i
  obtain ⟨y,k⟩ := bare ok (!i)
  rw [h,k]
  by_cases same : y = x
  · rw [same]
  obtain ⟨u,t,θ,e⟩ := (ok i).1
  obtain ⟨ρ,set,keep,eq⟩ := overwrite ok h θ (P).R
  have hit : inst Q (A.read i u (P).R) := by
    refine ⟨ρ,?_⟩
    rintro (a|v|j)
    · exact (e (.inl a)).trans (eq (.inl a)).symm
    · exact (e (.inr (.inl v))).trans (eq (.inr v)).symm
    change A.read i u (P).R (A.port j) = (Q (A.port j)).eval ρ
    rcases (show j = i ∨ j = !i by cases j <;> cases i <;> simp) with rfl | rfl
    · rw [test,h,eval,set]
    · have other := e (A.port (!i))
      rw [fixed,k,eval] at other
      rw [fixed,k,eval,keep _ same,other]
  obtain ⟨_,bad⟩ := (ok i).2 _ _ hit
  cases (Tree.node.inj bad).1

theorem validate {i : Bool} {u : A.Data → T} {t : T} (openCase : inst Q (A.read i u t)) :
    u = A.full (fun y => u (.inl y)) ∧ A.Check i (fun y => u (.inl y)) := by
  have hit := (ok i).2 _ _ openCase
  obtain ⟨θ,h⟩ := openCase
  have same : A.read i u t (A.port i) = A.read i u t (A.port (!i)) := by
    rw [h,h,tied ok]
  rw [test,fixed] at same
  exact (A.diagonal i u).mp (same ▸ hit)

end Spec
end JCA.Restricted.Shallow
