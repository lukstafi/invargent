import JCA.Restricted.Instance
import JCA.Decision.Enumerate

namespace JCA.Restricted
open Programs Binary Binary.Problem Binary.Signature Pattern Decision Branching

/-- Count variables and nullary constructors as terms of height one. -/
def Bounded {S X : Type} {r : S → Nat} (P : Program r X) (n : Nat) :=
  ∀ i, (∀ x, height (P.K i x) ≤ n) ∧ (∀ y, height (P.U i y) ≤ n)

namespace Wide
open Grid
variable {G I H X Y S : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {r : S → Nat}

def top (xs : Cover X) (p : Bool → X → Pattern r H) :=
  (xs.both.items.map (fun v => height (p v.2 v.1))).foldr max 0

theorem top_le (xs : Cover X) (p : Bool → X → Pattern r H) (i : Bool) (x : X) :
    height (p i x) ≤ top xs p :=
  le_max (List.mem_map.mpr ⟨(x,i),xs.both.complete _,rfl⟩)

theorem rename_height (q : Pattern r X) (f : X → Y) :
    height (q.sub fun x => hole (f x)) = height q := by
  induction q <;> simp_all [height,sub]

theorem old_height (t : Raw) (q : Term X) : height ((old t).term q) = height q := by
  induction q with
  | hole => rfl
  | node b p ih =>
    simp only [old,Frames.term,sub,height] at *
    simp only [ih]
    rfl

theorem box_height (t : Raw) (i : Bool) : height (box t X i) ≤ 3 := by
  have sh (v : V t) : height (shape v) ≤ 2 := by
    rcases v with ⟨(_|_|x|⟨l,u⟩),_⟩
    · exact Nat.le_succ _
    · exact Nat.le_succ _
    · exact nomatch x
    · exact Nat.le_refl _
  apply (height_iff _).mp
  intro j
  rw [height_iff,rename_height,old_height,side]
  split
  · exact sh _
  · exact Nat.le_succ _

variable [DecidableEq H] [DecidableEq I] (E : R.Index) (A : Template H I)

omit [DecidableEq H] in
def bound :=
  max 3 (max (top (Spare.index E).variables (Fixed.K (Spare.index E))) (top E.coords A))

theorem depth (t : Raw) : Bounded (program E A t) (bound E A) := by
  intro i
  constructor
  · intro v
    change height ((old t).term (Fixed.K (Spare.index E) i v)) ≤ _
    rw [old_height]
    exact Nat.le_trans (top_le _ _ _ _) (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
  · have old (y : Coord H I) : height (plug t (A i y)) ≤ bound E A := by
      rw [plug,old_height,rename_height]
      exact Nat.le_trans (top_le _ _ _ _) (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    rintro ((_ | h) | p)
    · exact Nat.le_trans (box_height _ _) (Nat.le_max_left ..)
    · exact old (.inl h)
    · exact old (.inr p)

theorem width (t : Raw) : Grid.rank t none = nodes t * 2 := by
  have len : (parts t).length = nodes t := by
    induction t with
    | fork l u ih jh => simp [parts,nodes,ih,jh]
    | _ => rfl
  change ((Grid.vars t).items.flatMap fun x => [(x,false),(x,true)]).length = _
  have aux (xs : List (V t)) :
      (xs.flatMap fun x => [(x,false),(x,true)]).length = xs.length * 2 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]; simp; omega
  rw [aux]
  simp [Grid.vars,len]

variable {J C : Type} [DecidableEq J] [DecidableEq C] [DecidableEq X]
    (M : Chains.System J C X) (x : X)

/-- A single height bound for all input words, even for arbitrarily
    deep words. The constructor Box may have unbounded arity. -/
theorem bounded (Γ : InvarGenT.Env) (inv : InvarGenT.Invariant) :
    ∃ k, ∀ w,
      Bounded (instanceOf M x w) k ∧
      (Core.Inhabits (instanceOf M x w) Grid.alphabet Γ inv ↔ ∃ d, M.Solves d ∧ d x = w) :=
  ⟨_,fun w => ⟨depth _ _ _,instance_iff M x w Γ inv⟩⟩

end Wide
end JCA.Restricted
