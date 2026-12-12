import JCA.PairRun.Power

namespace JCA.PairRun
open PairWords
open Words (Signature Letter Gate step spell)
variable {S A : Type} {rank : S → Nat} {n m k : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat) (d : Nat)
    (le : ∀ a, f a ≤ d)

/-- Bounded cost of looking up the letter number. Both projection from
    a finite index and linear search through a signature fit here. -/
abbrev Lookup (f : A → Nat) (d : Nat) := ∀ a, DAG.Run (f a) (4*d+1)

variable (lookup : Lookup f d)

theorem sub_spell (w : List (Letter rank)) (p : Pattern rank (Wire n)) :
    (spell w p).sub var = spell w (p.sub var) := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [spell,step,Pattern.sub,ih]

def codeRun (a : A) (p : Term rank n) :
    DAG.Run (spell (Code.letter s b f a) p) (10*d+24) :=
  let r := lookup a
  let t := GroupRun.powerRun b (r.result+1) p
  ⟨step s.g (step s.g t.result),r.ticks+t.ticks+16,
    by rw [t.correct,r.correct,power_spell]; rfl,
    by
      have := r.bound
      have h := t.bound
      have := r.correct
      have := le a
      unfold GroupRun.Loop.budget at h
      omega⟩

/-- The comparison tests one constant, one coded letter, a copy or
    a product. Only the first two require a run of unary nodes. -/
def comparison (j : Fin k) (g : Gate A (Fin m)) :
    DAG.Run (number (PairWords.compare s b f j g)) (10*d+6*k+112) :=
  let target := var (rank := rank) (.y (cell m j 2) 0)
  match g with
  | .unit _ =>
    let r := specialRun (X := Fin (count (extent m k))) s b j.val
    ⟨⟨r.result,target⟩,r.ticks+80,
      by rw [r.correct]; simp [number,PairWords.compare,Eqn.map,Pattern.sub,target],
      by have := r.bound; omega⟩
  | .letter a _ _ =>
    let r := codeRun s b f d le lookup a (var (.y (cell m j 1) 0))
    ⟨⟨r.result,target⟩,r.ticks+80,
      by rw [r.correct]; simp [number,PairWords.compare,Eqn.map,sub_spell,Pattern.sub,target],
      by have := r.bound; omega⟩
  | .copy .. =>
    ⟨⟨var (.y (cell m j 1) 0),target⟩,80,rfl,by omega⟩
  | .product .. =>
    ⟨⟨var (.y (cell m j 0) 0),target⟩,80,rfl,by omega⟩

variable (gs : Fin k → Gate A (Fin m))

/-- Three links, two local equalities and the computed comparison.
    The fixed charge includes the array reads and coordinate arithmetic. -/
def rowRun (j : Fin k) (tail : Page rank (extent m k)) :
    DAG.Run (indexed (row s b f gs j) ++ tail) (10*d+6*k+512) :=
  let r := comparison s b f d le lookup j (gs j)
  let left := cell m j 0
  let right := cell m j 1
  let twin := cell m j 3
  ⟨number (link gs j 0) :: number (link gs j 1) :: number (link gs j 2) ::
    ⟨var (.y right 0),var (.y twin 0)⟩ :: ⟨var (.h left 0),var (.y right 0)⟩ ::
    r.result :: tail,r.ticks+400,by rw [r.correct]; rfl,by have := r.bound; omega⟩

def comparisons :
    DAG.Run (indexed ((LowerRun.indices k).flatMap (row s b f gs)))
      (GroupRun.Loop.budget k (10*d+6*k+512)) :=
  let r := GroupRun.Loop.flatOnto (fun j => indexed (row s b f gs j))
    (rowRun s b f d le lookup gs) []
  r.change (by simp [indexed,List.map_flatMap,Function.comp_def])

end JCA.PairRun
