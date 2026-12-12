import JCA.Nested.Chain

namespace JCA.Nested.Crossing
open Pattern

abbrev inputs (i : Fin 3) := i < 2
def pin (b : Bool) : Fin 3 := if b then 1 else 0
variable {S : Type} {rank : S → Nat} (a : Tree rank)

def D (b : Bool) : Constraint rank (Fin 3) := [⟨hole (pin b),lift a⟩]
def C (b : Bool) : Constraint rank (Fin 3) := [⟨hole 2,hole (pin (!b))⟩]

theorem pre (b : Bool) (g : Env rank 3) : Holds (D a b) g ↔ g (pin b) = a := by
  simp [Holds,D,eval]

theorem post (b : Bool) (g : Env rank 3) : Holds (C b) g ↔ g 2 = g (pin (!b)) := by
  simp [Holds,C,eval]

theorem only (b : Bool) : InputOnly inputs (D a b) := by
  intro e mem i occ
  obtain rfl := List.mem_singleton.mp mem
  simp only [no_lift,or_false,occurs] at occ
  subst i
  cases b <;> decide

theorem joint : ∃ g, ∀ b, Holds (D a b) g :=
  ⟨fun _ => a,fun b => (pre a b _).mpr rfl⟩

theorem sentence : Sentence inputs (D a) C := by
  classical
  intro g
  let y := if g 0 = a then g 1 else g 0
  let t := fun i : Fin 3 => if i = 2 then y else g i
  refine ⟨t,?_,?_⟩
  · intro i hi
    change i < 2 at hi
    exact (if_neg (by omega)).symm
  · intro b hit
    apply (post b t).mpr
    rw [pre] at hit
    cases b <;> simp [pin] at hit <;> simp [t,y,pin,hit]
    exact Eq.symm

theorem not_nested (b : Bool) (v : Tree rank) (ne : v ≠ a) :
    ¬ Chain (D a) [b,!b] := by
  intro h
  let g : Env rank 3 := fun i => if i = pin b then a else v
  have active := (pre a b g).mpr (by simp [g])
  have bad := (pre a (!b) g).mp ((List.pairwise_cons.mp h).1 _ (.head _) _ active)
  cases b <;> simp [g,pin,ne] at bad

/-- Both rows are simultaneously active at the constant input pair.
    Any ground pair admits a reply. No term in the two inputs can give
    all those replies. The common witness itself is not the obstruction. -/
theorem impossible (A : Alphabet rank) : ¬ HasPrefixAnswer inputs (D a) C := by
  intro answer
  have common := (JCA.compatible (U := inputs) (D := D a) (C := C) A.base (only a) (joint a)).mp answer
  obtain ⟨B,η,s⟩ := (Certificate.joint_iff _ _ _ A).mp common
  have must (b : Bool) (t : Tree rank) :
      (B 2).eval (fun i => if i = pin b then a else t) = t := by
    let g := fun i : Fin 3 => if i = pin b then a else t
    have hit : Holds (D a b) (applyTo B g) :=
      input_substitution (only a b) (g := g) (fun i hi => by simp [applyTo,s.scope.1 i hi,eval])
        ((pre a b g).mpr (by simp [g]))
    have h := (s.each b).relevance g ((holds_map ..).mpr hit)
    have c := (post b (applyTo B g)).mp ((holds_map ..).mp h)
    have left : inputs (pin (!b)) := by cases b <;> decide
    have ne : pin (!b) ≠ pin b := by cases b <;> decide
    simpa only [applyTo,s.scope.1 _ left,eval,g,if_neg ne] using c
  cases eq : B 2 with
  | node f args =>
    obtain ⟨v,h⟩ := A.avoid f
    have bad := must false v
    rw [eq] at bad
    exact h _ bad.symm
  | hole i =>
    have lt := (s.scope.2 2 (by decide) i (by rw [eq]; exact rfl)).2
    have name : ∃ b, i = pin b := by
      by_cases h : i = 0
      · exact ⟨false,h⟩
      · exact ⟨true,show i = 1 by omega⟩
    obtain ⟨b,rfl⟩ := name
    cases a with
    | node f args =>
      obtain ⟨v,h⟩ := A.avoid f
      have bad := must b v
      rw [eq,eval,if_pos rfl] at bad
      exact h _ bad.symm

end JCA.Nested.Crossing
