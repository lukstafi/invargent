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

private theorem has_nullary (t : Tree rank) : ∃ a, rank a = 0 := by
  induction t with
  | node g args ih =>
    by_cases h : rank g = 0
    · exact ⟨g,h⟩
    · exact ih ⟨0,by omega⟩

theorem available (A : Alphabet rank) : Nonempty (Markers rank) := by
  obtain ⟨x,h⟩ := has_nullary A.base
  by_cases e : x = A.first
  · exact ⟨⟨x,A.second,h,fun eq => A.diff (e.symm.trans eq)⟩⟩
  · exact ⟨⟨x,A.first,h,e⟩⟩

theorem positive_markers (t : Tree rank) (g : S) (h : 0 < rank g) :
    ∃ M : Markers rank, 0 < rank M.b := by
  obtain ⟨x,e⟩ := has_nullary t
  have diff : x ≠ g := by intro eq; rw [eq] at e; omega
  exact ⟨⟨x,g,e,diff⟩,h⟩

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

def embed : Tree binary → Tree rank
  | .node x _ => M.pin x

theorem embed_injective {u v} (eq : M.embed u = M.embed v) : u = v := by
  obtain ⟨x,p⟩ := u
  obtain ⟨y,q⟩ := v
  obtain rfl := M.injective (show M.pin x = M.pin y from eq)
  have same : p = q := funext fun i => nomatch i
  rw [same]

end Markers
end JCA.BitPins
