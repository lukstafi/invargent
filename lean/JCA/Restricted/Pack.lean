import JCA.Restricted.Semantics
import JCA.Programs.Executable

namespace JCA.Restricted.Packed
open Programs Binary.Signature Pattern Branching

variable {X H : Type}

def one : Roster Unit := ⟨[()],by simp,by simp⟩

/-- T, E₁ and E₂ now each take a single argument. -/
def signature : Program arity Unit where
  xs := one
  β _ := Unit
  γ _ := Unit
  beta _ := one
  gamma _ := one
  K _ _ := hole ()
  U _ _ := hole ()

theorem unary (i : Bool) :
    signature.rank .tag = 1 ∧ signature.rank (.field i) = 1 := ⟨rfl,rfl⟩

abbrev Ty := signature.Ty
abbrev Term (H : Type) := signature.Term H

def link (s t : Term H) : Term H :=
  node (.original true) fun i => if i.val = 0 then s else t
def nil : Term H := node (.original false) fun i => nomatch i
def linkG (s t : Ty) : Ty :=
  .node (.original true) fun i => if i.val = 0 then s else t
def nilG : Ty := .node (.original false) fun i => nomatch i

def spine (p : X → Term H) : List X → Term H
  | [] => nil
  | x :: xs => link (p x) (spine p xs)

def spineG (p : X → Ty) : List X → Ty
  | [] => nilG
  | x :: xs => linkG (p x) (spineG p xs)

def pack (xs : Roster X) (p : X → Term H) := spine p xs.items
def packG (xs : Roster X) (p : X → Ty) := spineG p xs.items

@[simp] theorem pack_eval (xs : Roster X) (p : X → Term H) (θ : H → Ty) :
    (pack xs p).eval θ = packG xs (fun x => (p x).eval θ) := by
  unfold pack packG
  induction xs.items with
  | nil =>
    rw [spine,spineG,nil,eval,nilG]
    congr 1; funext i; exact nomatch i
  | cons x ys ih =>
    rw [spine,spineG,link,eval,linkG]
    congr 1; funext i; split
    · rfl
    · exact ih

theorem unpack {p q : X → Ty} (xs : List X) (eq : spineG p xs = spineG q xs) :
    ∀ x ∈ xs, p x = q x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e := eq_of_heq (Tree.node.inj eq).2
    exact List.forall_mem_cons.mpr
      ⟨congrFun e ⟨0,by decide⟩,ih (congrFun e ⟨1,by decide⟩)⟩

@[simp] theorem pack_inj {xs : Roster X} {p q : X → Ty} :
    packG xs p = packG xs q ↔ p = q :=
  ⟨fun h => funext fun x => unpack _ h x (xs.complete x),congrArg _⟩

variable (P : Program arity X)

def k (i : Bool) (x : X) := signature.extend.term (P.K i x)
def u (i : Bool) (y : P.β i) := signature.extend.term (P.U i y)
def before (i : Bool) (b : P.β i → Ty) (x : X) := (k P i x).eval b
def after (i : Bool) (c : P.γ i → Ty) (y : P.β i) := (u P i y).eval c

/-- The three index terms occurring in the signatures
    Kᵢ : Eᵢ(field) → T(result) and Uᵢ : Eᵢ(input) → R. -/
def field (i : Bool) := pack (P.beta i) (fun y => hole y)
def result (i : Bool) := pack P.xs (k P i)
def input (i : Bool) := pack (P.beta i) (u P i)

end JCA.Restricted.Packed
