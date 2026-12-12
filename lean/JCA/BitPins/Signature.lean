import JCA.LinearExamples.Question

namespace JCA.BitPins
open Pattern

variable {S H : Type} {rank : S → Nat}

/-- The two pins are a nullary symbol and a different constructor
    applied only to copies of that symbol. -/
structure Markers (rank : S → Nat) where
  a : S
  b : S
  nullary : rank a = 0
  diff : a ≠ b

theorem available (A : Alphabet rank) : Nonempty (Markers rank) := by
  obtain ⟨⟨x,h⟩⟩ := Certificate.has_zero A.base
  by_cases e : x = A.first
  · exact ⟨⟨x,A.second,h,fun eq => A.diff (e.symm.trans eq)⟩⟩
  · exact ⟨⟨x,A.first,h,e⟩⟩

theorem positive_markers (t : Tree rank) (g : S) (h : 0 < rank g) :
    ∃ M : Markers rank, M.b = g := by
  obtain ⟨⟨x,e⟩⟩ := Certificate.has_zero t
  have diff : x ≠ g := by intro eq; rw [eq] at e; omega
  exact ⟨⟨x,g,e,diff⟩,rfl⟩

/-- A separate algebra with just two constants. -/
def binary (_ : Bool) := 0

def flag (x : Bool) : Tree binary := .node x fun i => nomatch i

def two : Alphabet binary := ⟨flag false,false,true,by decide⟩

namespace Markers
variable (M : Markers rank)

def base : Tree rank := .node M.a (fun i => Fin.elim0 (Fin.cast M.nullary i))

def pin : Bool → Tree rank
  | false => M.base
  | true => .node M.b fun _ => M.base

def alphabet : Alphabet rank := ⟨M.base,M.a,M.b,M.diff⟩

theorem distinct : M.pin false ≠ M.pin true :=
  fun eq => M.diff (Tree.node.inj eq).1

theorem injective {x y : Bool} (eq : M.pin x = M.pin y) : x = y := by
  cases x <;> cases y <;> first | rfl | exact (M.distinct eq).elim | exact (M.distinct eq.symm).elim

/-- The all-base example rules out any visible constructor with
    children, even when the ambient signature allows branching. -/
theorem shape (p : Pattern rank H) (θ : H → Tree rank) (eq : p.eval θ = M.base) :
    p = lift M.base ∨ ∃ h, p = hole h := by
  cases p with
  | hole h => exact .inr ⟨h,rfl⟩
  | node g args =>
    have e : g = M.a := (Tree.node.inj eq).1
    subst g
    left
    rw [base,lift]
    congr 1
    funext i
    exact Fin.elim0 (Fin.cast M.nullary i)

/-- Choose which Boolean value maps to the observed constant. -/
def embed : Tree binary → Tree binary → Tree rank
  | .node fixed _, .node x _ => M.pin (fixed != x)

theorem embed_base (a : Tree binary) : M.embed a a = M.base := by
  cases a with
  | node b _ => cases b <;> rfl

theorem embed_injective (a : Tree binary) {u v} (eq : M.embed a u = M.embed a v) : u = v := by
  obtain ⟨b,_⟩ := a
  obtain ⟨x,p⟩ := u
  obtain ⟨y,q⟩ := v
  have labels : (b != x) = (b != y) := M.injective eq
  have same : x = y := by cases b <;> cases x <;> cases y <;> first | rfl | contradiction
  subst y
  rw [show p = q from funext fun i => nomatch i]

end Markers
end JCA.BitPins
