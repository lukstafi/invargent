import JCA.Restricted.Disjoint
import JCA.Maximal.Local

namespace JCA.Restricted.Shallow
open Binary Binary.Signature Pattern Branching Programs
open Maximal.Relax (terms root_mem)

variable {X Y H : Type}

/-- Old constructor indices k with named residuals. A single equation
    c is to hold at every opening of each arm. -/
structure Spec (X Y : Type) where
  xs : Cover X
  ys : Cover Y
  k : Bool → X → Term Y
  copy : Y → X
  residual : ∀ i y, k i (copy y) = hole y
  c : Bool → JCA.Eqn arity Y

theorem child {s : Bool} {args : Fin (arity s) → Term Y}
    {p : Term Y} (h : node s args ∈ terms p) (i : Fin (arity s)) : args i ∈ terms p := by
  induction p with
  | hole => simp [terms] at h
  | node b f ih =>
    rcases List.mem_cons.mp h with e | h
    · rw [← e]
      exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,root_mem _⟩)
    obtain ⟨_,m,h⟩ := List.mem_flatten.mp h
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp m
    exact .tail _ (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,ih j h⟩)

namespace Spec
variable (A : Spec X Y)

def roots := [false,true].flatMap fun i => (A.c i).lhs :: (A.c i).rhs :: A.xs.items.map (A.k i)
def all := A.roots.flatMap terms
abbrev Gate := {p // p ∈ A.all}
def gates : Cover A.Gate := ⟨A.all.attach,List.mem_attach _⟩

def entry (i : Bool) (x : X) : A.Gate :=
  ⟨A.k i x,List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨i,Separate.bits.complete _,by simp [A.xs.complete]⟩,root_mem _⟩⟩

def endpt (i b : Bool) : A.Gate :=
  ⟨if b then (A.c i).lhs else (A.c i).rhs,List.mem_flatMap.mpr ⟨_,List.mem_flatMap.mpr
    ⟨i,Separate.bits.complete _,by split <;> simp⟩,root_mem _⟩⟩

abbrev Data := Y ⊕ A.Gate
abbrev Field := A.Data ⊕ Unit
abbrev Public := X ⊕ (A.Gate ⊕ Bool)
abbrev Block := A.Data ⊕ (A.Gate ⊕ Bool)
abbrev Param := A.Data ⊕ A.Field

def data : Cover A.Data := A.ys.sum A.gates
def public : Cover A.Public := A.xs.sum (A.gates.sum Separate.bits)
def block : Cover A.Block := A.data.sum (A.gates.sum Separate.bits)

def gate : A.Gate → Term A.Data
  | ⟨.hole y,_⟩ => hole (.inl y)
  | ⟨.node s args,h⟩ => node s fun j => hole (.inr ⟨args j,by
    obtain ⟨p,m,h⟩ := List.mem_flatMap.mp h
    exact List.mem_flatMap.mpr ⟨p,m,child h j⟩⟩)

def slot (i : Bool) : A.Block → A.Data
  | .inl z => z
  | .inr (.inl v) => .inr v
  | .inr (.inr b) => .inr (A.endpt i b)

/-- Check the same array twice, as a vector of values and as the
    one-step gate expressions. The last two values have to coincide. -/
def demand : A.Block → Term A.Field
  | .inl z => hole (.inl z)
  | .inr (.inl v) => (A.gate v).sub (fun z => hole (.inl z))
  | .inr (.inr _) => hole (.inr ())

end Spec
end JCA.Restricted.Shallow
