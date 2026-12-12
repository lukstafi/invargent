import JCA.LocalSlots.Threshold
import JCA.Constants.Distinct

namespace JCA.LocalSlots
open Programs Pattern Branching

variable {S H X : Type} {r : S → Nat} {n m l : Nat}

/-- One nullary symbol and n ground types different from it. -/
structure Pins (r : S → Nat) (n : Nat) where
  pin : S
  zero : r pin = 0
  target : Fin n → Tree r
  clash : ∀ i f, target i ≠ .node pin f

namespace Pins

def Distinct (A : Pins r n) := ∀ i j, A.target i = A.target j → i = j

def indices (n : Nat) : Roster (Fin n) :=
  ⟨List.ofFn id,fun x => List.mem_ofFn.mpr ⟨x,rfl⟩, Constants.nodup_ofFn fun _ _ h => h⟩

def slots (m n : Nat) : Roster (Fin m ⊕ Fin n) where
  items := List.ofFn Sum.inl ++ List.ofFn Sum.inr
  complete := by
    rintro (i|j)
    · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    · exact List.mem_append_right _ (List.mem_ofFn.mpr ⟨j,rfl⟩)
  unique := by
    apply List.pairwise_append.mpr
    refine ⟨Constants.nodup_ofFn fun _ _ e => Sum.inl.inj e,
      Constants.nodup_ofFn fun _ _ e => Sum.inr.inj e,?_⟩
    intro u mu v mv h
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp mu
    obtain ⟨_,rfl⟩ := List.mem_ofFn.mp mv
    contradiction

variable (A : Pins r n) (m : Nat)

def atom : Tree r := .node A.pin (fun j => Fin.elim0 (Fin.cast A.zero j))

/-- The first case opens when all m donor indices show the pin.
    It demands the same value at each of the n targets. The second
    opens when the targets show n different ground trees. -/
def program : Program r (Fin m ⊕ Fin n) where
  xs := slots m n
  β
    | false => Fin n
    | true => Fin m
  γ
    | false => Fin 0
    | true => Fin m
  beta
    | false => indices n
    | true => indices m
  gamma
    | false => indices 0
    | true => indices m
  K
    | false, .inl _ => lift A.atom
    | false, .inr j => hole j
    | true, .inl i => hole i
    | true, .inr j => lift (A.target j)
  U
    | false, _ => lift A.atom
    | true, i => hole i

local notation "P" => A.program m

instance fieldEq : ∀ i, DecidableEq ((P).β i)
  | false => inferInstanceAs (DecidableEq (Fin n))
  | true => inferInstanceAs (DecidableEq (Fin m))

instance argEq : ∀ i, DecidableEq ((P).γ i)
  | false => inferInstanceAs (DecidableEq (Fin 0))
  | true => inferInstanceAs (DecidableEq (Fin m))

theorem apart : Restricted.NoCross P := by
  rintro (_|_) <;> constructor
  · rintro (x|x) (y|y) <;> simp [program,occurs]
  · simp [program]
  · rintro (x|x) (y|y) <;> simp [program,occurs]
  · simp [program,occurs]

theorem clear : Clear P := by
  rintro (_|_) y h
  · exact (h (.inr y) rfl).elim
  · exact ⟨y,rfl⟩

theorem depth_lift (t : Tree r) : Decision.height (lift t : Pattern r H) = t.depth := by
  induction t <;> simp_all [lift,Decision.height,Tree.depth]

theorem depth_atom : A.atom.depth = 1 := by
  rw [atom,Tree.depth]
  have e (f : Fin (r A.pin) → Nat) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,A.zero])
  rw [e]
  rfl

theorem bounded {d : Nat} (pos : 0 < d) (h : ∀ j, (A.target j).depth ≤ d) :
    Restricted.Bounded P d := by
  rintro (_|_) <;> constructor
  · rintro (x|x) <;> simp only [program,depth_lift,depth_atom] <;> exact pos
  · intro _; simpa only [program,depth_lift,depth_atom] using pos
  · rintro (x|x)
    · exact pos
    · simpa only [program,depth_lift] using h x
  · exact fun _ => pos

end Pins
end JCA.LocalSlots
