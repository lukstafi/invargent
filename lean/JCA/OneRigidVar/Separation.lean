import JCA.OneRigidVar.Marks
import JCA.OneRigidVar.Size

/- A polynomial family of n linear goals needs exponentially many
   shared nodes when written as one equivalent goal. -/
namespace JCA.OneRigidVar.Marks
open Chains TreeTest

def unit : Binary.Cover Unit := ⟨[()],by simp⟩

def indices (n : Nat) : Binary.Cover (Fin n) :=
  ⟨List.finRange n,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

variable {n : Nat}

def clip (n k : Nat) : Fin (n+1) := ⟨min k n,by omega⟩

def reader (i : Fin n) : Machine Unit (Fin (n+1) × Bool) where
  constants := unit
  states := (indices (n+1)).both
  leaf _ := (clip n 0,false)
  fork a b := (clip n (a.1.val+1),decide (a.1.val = i.val) || b.2)

theorem reader_depth (i : Fin n) (t : T) :
    ((reader i).eval t).1.val = min (depth t) n := by
  induction t with
  | leaf => rfl
  | fork l r ih _ =>
    change min (((reader i).eval l).1.val+1) n = min (depth l + 1) n
    rw [ih]
    omega

theorem reader_iff (i : Fin n) (t : T) :
    ((reader i).eval t).2 ↔ seen i.val t := by
  induction t with
  | leaf => exact ⟨by simp [Machine.eval,reader],by simp [seen]⟩
  | fork l r _ ih =>
    change (decide (((reader i).eval l).1.val = i.val) || ((reader i).eval r).2) = true ↔ _
    rw [Bool.or_eq_true_iff,decide_eq_true_eq,reader_depth,seen,ih]
    exact or_congr (by omega) Iff.rfl

def x : Term Unit Unit := .leaf (.inr ())

def query (i : Fin n) : Goal Unit Unit := Anchor.equation (reader i) () Prod.snd x

def system (n : Nat) := Goal.system (indices n) unit unit () query

theorem query_iff (i : Fin n) (d : Unit → T) : (query i).Holds d ↔ seen i.val (d ()) :=
  (Anchor.equation_iff (reader i) () Prod.snd x d).trans (reader_iff i _)

theorem solves_iff (n : Nat) (d : Unit → T) : (system n).Solves d ↔ Full n (d ()) :=
  ⟨fun h i => (query_iff i d).mp (h i),fun h i => (query_iff i d).mpr (h i)⟩

theorem reader_size (i : Fin n) : (reader i).states.items.length = 2*(n+1) := by
  have len (xs : List (Fin (n+1))) :
      (xs.flatMap fun a => [(a,false),(a,true)]).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [ih,Nat.mul_succ]
  have e := len (List.finRange (n+1))
  rw [List.length_finRange] at e
  exact e

def localWidth (n : Nat) := Anchor.width (2*(n+1)) 1 1

def certificate (i : Fin n) : (query i).Input (localWidth n) := by
  have b := Anchor.input (reader i) () Prod.snd x
  rw [reader_size] at b
  exact b

def size (n : Nat) := n * localWidth n + localWidth n + n + 1 + 1

def input (n : Nat) : (system n).Input (size n) := by
  have b := Goal.bundle (indices n) unit unit () query certificate
    (localWidth n) (fun _ => Nat.le_refl _)
  have eq : Goal.size (indices n) unit unit (localWidth n) = size n := by
    simp [Goal.size,indices,unit,size]
  rw [eq] at b
  exact b

/-- Cost of preserving all solutions when collapsing these n goals.
    The replacement may use nonlinear terms and arbitrary ground rules. -/
theorem separation (n : Nat) (G : Goal Unit Unit) {k : Nat} (B : G.Input k)
    (same : ∀ d, G.Holds d ↔ (system n).Solves d) : 2^n ≤ 2*k+1 :=
  goal_lower G B (fun t => (same _).trans (solves_iff n (fun _ => t)))

theorem collapse_cost (n : Nat) {k : Nat} (B : (collapse (system n)).Input k) :
    2^n ≤ 2*k+1 :=
  separation n _ B (collapse_iff _)

/-- With m goals, width k can distinguish at most (2k+1)^m patterns. -/
theorem tradeoff {I : Type} (n : Nat) (P : System I Unit Unit) {k : Nat} (B : P.Input k)
    (same : ∀ d, P.Solves d ↔ (system n).Solves d) :
    2^n ≤ (2*k+1)^P.goals.items.length :=
  lower (recognize P) (covered_conjunction P B _) (fun t =>
    (recognize_iff P t).trans ((same _).trans (solves_iff n (fun _ => t))))

theorem satisfiable (n : Nat) : ∃ d, (system n).Solves d := by
  refine ⟨fun _ => prefixMarks (List.finRange n) (.leaf ()), (solves_iff n _).mpr ?_⟩
  intro i
  exact (seen_prefix _ _ _).mpr (.inl (List.mem_ofFn.mpr ⟨i,rfl⟩))

end JCA.OneRigidVar.Marks
