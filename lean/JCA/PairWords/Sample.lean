import JCA.PairWords.Blocks
import JCA.PairWords.Code

namespace JCA.PairWords
open Words Wire Pattern
open Groups (Port Ports ports each)
variable {S A X : Type} {rank : S → Nat} {m k n : Nat}

def desc (gs : Fin k → Gate A (Fin m)) (i : Group m k) (t : Nat) : Option (Key (extent m k)) :=
  blocks (fun x => some (.link (base k x) t)) (fun j r =>
    if t = 0 then if r = 0 then none else some (.gate j.val)
    else if t = 1 then some (.link (home gs j r) (cell m j r).val)
    else some (.link (cell m j r) t)) i

def fields (g : Letter rank) (r : X) := step g (step g (hole r))

variable (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (gs : Fin k → Gate A (Fin m))

def marker (i : Group m k) (j : Port i) : Eqn rank (Wire (extent m k)) :=
  ⟨hole (h i j),match desc gs i j.val with
    | none => fields s.g (rest i)
    | some a => lift (value s b a)⟩

def targets (v : Fin (extent m k) → Tree rank) (i : Group m k) (t : Nat) :=
  match desc gs i t with
  | none => next s.g (next s.g (v i))
  | some a => value s b a

def link (j : Fin k) (r : Fin 4) : Eqn rank (Wire (extent m k)) :=
  let i := cell m j r
  let a := home gs j r
  ⟨hole (y i (second i)),hole (y a (send a i))⟩

def compare (j : Fin k) (g : Gate A (Fin m)) : Eqn rank (Wire (extent m k)) :=
  ⟨match g with
    | .unit _ => lift (special s b j.val)
    | .letter a _ _ => spell (Code.letter s b f a) (hole (y (cell m j 1) 0))
    | .copy .. => hole (y (cell m j 1) 0)
    | .product .. => hole (y (cell m j 0) 0),
    hole (y (cell m j 2) 0)⟩

def row (j : Fin k) : Clause rank (extent m k) :=
  [link gs j 0,link gs j 1,link gs j 2,
   ⟨hole (y (cell m j 1) 0),hole (y (cell m j 3) 0)⟩,
   ⟨hole (h (cell m j 0) 0),hole (y (cell m j 1) 0)⟩,
   compare s b f j (gs j)]

def sample : Clause rank (extent m k) :=
  ports (marker s b gs) ++ (LowerRun.indices k).flatMap (row s b f gs)

def Equal (v : Wire n → Tree rank) (e : Eqn rank (Wire n)) := e.lhs.eval v = e.rhs.eval v

structure Check (v : Wire (extent m k) → Tree rank) : Prop where
  atH : ∀ i j, v (h i j) = targets s b gs (v ∘ rest) i j.val
  copy : ∀ j r, r ≠ 3 → Equal v (link gs j r)
  twin : ∀ j, v (y (cell m j 1) 0) = v (y (cell m j 3) 0)
  useY : ∀ j, v (h (cell m j 0) 0) = v (y (cell m j 1) 0)
  test : ∀ j, Equal v (compare s b f j (gs j))

theorem sample_iff (v) : Holds (sample s b f gs) v ↔ Check s b f gs v := by
  have all : Holds (ports (marker s b gs)) v ↔
      ∀ i j, v (h i j) = targets s b gs (v ∘ rest) i j.val := by
    rw [Holds,each]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    simp only [marker,targets]
    split <;> simp [fields,Pattern.eval]
  have both (u w : Clause rank (extent m k)) : Holds (u ++ w) v ↔ Holds u v ∧ Holds w v :=
    List.forall_mem_append
  rw [sample,both,all]
  simp only [Holds,List.forall_mem_flatMap,LowerRun.covered,forall_const,row,
    List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Pattern.eval]
  constructor
  · rintro ⟨a,h⟩
    refine ⟨a,fun j r hr => ?_,fun j => (h j).2.2.2.1,fun j => (h j).2.2.2.2.1,
      fun j => (h j).2.2.2.2.2⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl|rfl|rfl
    · exact (h j).1
    · exact (h j).2.1
    · exact (h j).2.2.1
  · intro h
    exact ⟨h.atH,fun j => ⟨h.copy j 0 (by decide),h.copy j 1 (by decide),
      h.copy j 2 (by decide),h.twin j,h.useY j,h.test j⟩⟩

end JCA.PairWords
