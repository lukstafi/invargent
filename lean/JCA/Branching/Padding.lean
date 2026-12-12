import JCA.Branching.Frames
import JCA.BinarySignature

namespace JCA.Branching
open Pattern Binary.Signature

variable {S X I : Type} {r : S → Nat}

structure Padding (r : S → Nat) where
  a : S
  f : S
  zero : r a = 0
  branch : 2 ≤ r f

def source : Alphabet arity := ⟨atom,false,true,by decide⟩

def leaf : Term X := .node false (fun i => nomatch i)
def fork (x y : Term X) : Term X := .node true fun i => if i.val = 0 then x else y

/-- Pack the arguments of an unfamiliar constructor in a list.
    Retaining all arguments lets us reuse the non-erasing transfer. -/
def list : {n : Nat} → (Fin n → Term X) → Term X
  | 0,_ => leaf
  | _+1,args => fork (args 0) (list (fun i => args i.succ))

theorem occurs_list {n : Nat} (args : Fin n → Term X) (i : Fin n) {x : X}
    (h : occurs x (args i)) : occurs x (list args) := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    rw [list]
    cases i using Fin.cases with
    | zero => exact ⟨⟨0,by decide⟩,h⟩
    | succ j => exact ⟨⟨1,by decide⟩,ih (fun i => args i.succ) j h⟩

namespace Padding

variable (P : Padding r)

def zeroElim (i : Fin (r P.a)) : False := by
  have := i.isLt
  have := P.zero
  omega

def alphabet : Alphabet r where
  base := .node P.a fun i => (P.zeroElim i).elim
  first := P.a
  second := P.f
  diff := fun eq => by
    have h := P.zero
    rw [eq] at h
    have := P.branch
    omega

def null : Pattern r X := .node P.a fun i => (P.zeroElim i).elim
def pair (x y : Pattern r X) : Pattern r X :=
  .node P.f fun i => if i.val = 0 then x else if i.val = 1 then y else P.null

def pad : Frames arity r where
  frame
    | false => P.null
    | true => P.pair (hole ⟨0,by decide⟩) (hole ⟨1,by decide⟩)

def first : Fin (r P.f) := ⟨0,by have := P.branch; omega⟩
def second : Fin (r P.f) := ⟨1,P.branch⟩

theorem pad_keeps : P.pad.Keeps := by
  rintro (_|_) i
  · exact nomatch i
  · rcases two i with rfl | rfl
    · exact ⟨P.first,rfl⟩
    · exact ⟨P.second,rfl⟩

noncomputable def unpad : Frames r arity := by
  classical
  exact ⟨fun s =>
    if h : s = P.f then
      fork (hole ⟨0,by rw [h]; exact P.first.isLt⟩) (hole ⟨1,by rw [h]; exact P.second.isLt⟩)
    else list hole⟩

theorem unpad_keeps (binary : r P.f = 2) : P.unpad.Keeps := by
  classical
  intro s i
  unfold unpad
  by_cases h : s = P.f
  · subst s
    simp only [dif_pos rfl]
    have cases : i = P.first ∨ i = P.second := by
      simp only [first,second,Fin.ext_iff]; omega
    rcases cases with rfl | rfl
    · exact ⟨⟨0,by decide⟩,rfl⟩
    · exact ⟨⟨1,by decide⟩,rfl⟩
  · simp only [dif_neg h]
    exact occurs_list hole i rfl

theorem list_zero {n : Nat} (eq : n = 0) (args : Fin n → Term X) :
    list args = leaf := by subst n; rfl

@[simp] theorem unpad_null : P.unpad.term (P.null : Pattern r X) = leaf := by
  classical
  rw [null,Frames.term]
  have diff : P.a ≠ P.f := P.alphabet.diff
  simp only [unpad,dif_neg diff,list_zero P.zero]
  unfold leaf; rw [sub]
  congr 1; funext i; exact nomatch i

@[simp] theorem unpad_pair (x y : Pattern r X) : P.unpad.term (P.pair x y) =
    fork (P.unpad.term x) (P.unpad.term y) := by
  classical
  rw [pair,Frames.term]
  simp only [unpad,dif_pos True.intro,fork,sub]
  congr 1; funext i; rcases two i with rfl | rfl <;> rfl

@[simp] theorem sub_null {Y : Type} (θ : X → Pattern r Y) :
    (P.null).sub θ = P.null := by
  rw [null,sub,null]
  congr 1; funext i; exact (P.zeroElim i).elim

@[simp] theorem sub_pair {Y : Type} (θ : X → Pattern r Y) (x y : Pattern r X) :
    (P.pair x y).sub θ = P.pair (x.sub θ) (y.sub θ) := by
  rw [pair,sub,pair]
  congr 1; funext i; split
  · rfl
  · split
    · rfl
    · exact P.sub_null _

@[simp] theorem roundtrip (p : Term X) : P.unpad.term (P.pad.term p) = p := by
  induction p with
  | hole => rfl
  | node s args ih =>
    cases s
    · rw [Frames.term]
      change P.unpad.term (P.null.sub _) = _
      rw [sub_null,unpad_null,leaf]
      congr 1; funext i; exact nomatch i
    · rw [Frames.term]
      change P.unpad.term ((P.pair _ _).sub _) = _
      rw [sub_pair,sub,sub,unpad_pair,fork]
      congr 1; funext i
      rcases two i with rfl | rfl <;> exact ih _

@[simp] theorem roundtrip_D (D : Constraint arity X) :
    P.unpad.translate (P.pad.translate D) = D := by
  induction D with
  | nil => rfl
  | cons e D ih =>
    change P.unpad.eqn (P.pad.eqn e) :: P.unpad.translate (P.pad.translate D) = _
    simp only [Frames.eqn,roundtrip,ih]

end Padding
end JCA.Branching

namespace JCA.Branching.Padding
open Binary.Signature

variable {S X I : Type} {r : S → Nat} (P : Padding r)

def rows (D : I → Constraint arity X) := fun i => P.pad.translate (D i)

@[simp] theorem row_length (D : I → Constraint arity X) (i : I) :
    (P.rows D i).length = (D i).length := P.pad.length _

theorem forward {D C : I → Constraint arity X} (h : HasAnswer D C) :
    HasAnswer (P.rows D) (P.rows C) := P.pad.hasAnswer source P.pad_keeps h

/-- For a genuine signature extension, even arbitrary instances have
    exactly the same answer existence. -/
theorem extension (binary : r P.f = 2) (D C : I → Constraint arity X) :
    HasAnswer (P.rows D) (P.rows C) ↔ HasAnswer D C := by
  refine ⟨?_,P.forward⟩
  intro h
  simpa only [rows,roundtrip_D] using P.unpad.hasAnswer P.alphabet (P.unpad_keeps binary) h

theorem prefix_forward {n : Nat} {U : Fin n → Prop} {D C : I → Constraint arity (Fin n)}
    (h : HasPrefixAnswer U D C) : HasPrefixAnswer U (P.rows D) (P.rows C) :=
  P.pad.hasPrefixAnswer source P.pad_keeps P.alphabet h

theorem prefix_extension (binary : r P.f = 2) {n : Nat} (U : Fin n → Prop)
    (D C : I → Constraint arity (Fin n)) :
    HasPrefixAnswer U (P.rows D) (P.rows C) ↔ HasPrefixAnswer U D C := by
  refine ⟨?_,P.prefix_forward⟩
  intro h
  simpa only [rows,roundtrip_D] using
    P.unpad.hasPrefixAnswer P.alphabet (P.unpad_keeps binary) source h

end JCA.Branching.Padding
