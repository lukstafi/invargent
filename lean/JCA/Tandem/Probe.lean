import JCA.Tandem.Growth

namespace JCA.Tandem.Growth
open Words Pattern
variable {S H : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (d : Fin n → Nat)

def tag (i : Fin n) := List.replicate (d i) s.g

def raise : Constraint rank (Place n) :=
  (LowerRun.indices n).map fun i => ⟨hole (h i),spell (tag s d i) (lift s.base)⟩

def response : Constraint rank (Place n) :=
  (LowerRun.indices n).map fun i => ⟨hole (y i),spell (tag s d i) (hole (z i))⟩

def pre (e : Constraint rank (Place n)) : Option Bool → Constraint rank (Place n)
  | none => raise s d
  | some b => D e b

def post : Option Bool → Constraint rank (Place n)
  | none => response s d
  | some b => C s n b

theorem raise_iff (g : Place n → Tree rank) :
    Holds (raise s d) g ↔ ∀ i, g (h i) = applyWord (tag s d i) s.base := by
  simp [Holds,raise,Pattern.eval,LowerRun.covered]

theorem response_iff (g : Place n → Tree rank) :
    Holds (response s d) g ↔ ∀ i, g (y i) = applyWord (tag s d i) (g (z i)) := by
  simp [Holds,response,Pattern.eval,LowerRun.covered]

variable (pos : ∀ i, 0 < d i) (band : ∀ i j k, d i < d j + d k)
    {e : Constraint rank (Place n)} {P : Place n → Pattern rank H}

include pos band in
theorem probe (ok : Answers (pre s d e) (post s d) (inst P)) :
    ∃ p : Fin n → H, (∀ i, P (h i) = hole (p i)) ∧ Probe s p (P ∘ z) (P ∘ y) d := by
  obtain ⟨v,⟨θ,first⟩,meet⟩ := (ok (some false)).1
  obtain ⟨u,⟨ρ,second⟩,up⟩ := (ok none).1
  have low := (result_iff s v).mp ((ok (some false)).2 v ⟨θ,first⟩ meet)
  have high := (raise_iff s d u).mp up
  have bare (i) : ∃ p, P (h i) = hole p := by
    have l := low i
    have r := high i
    rw [first] at l
    rw [second] at r
    cases t : P (h i) with
    | hole x => exact ⟨x,rfl⟩
    | node f xs =>
      rw [t] at l r
      have a : f = s.a := (Tree.node.inj l).1
      have b : f = s.g.val := by
        rw [tag,← Nat.succ_pred_eq_of_pos (pos i),List.replicate_succ,applyWord] at r
        exact (Tree.node.inj r).1
      exact (s.diff (a.symm.trans b)).elim
  obtain ⟨p,hp⟩ := Classical.skolem.mp bare
  refine ⟨p,hp,⟨pos,band,⟨θ,fun i => ?_,fun i => ?_⟩,?_,⟨ρ,fun i => ?_⟩⟩⟩
  · simpa only [first,hp,Pattern.eval] using low i
  · simpa only [first] using (demand_iff v).mp meet i
  · intro φ input i
    let g := fun x => (P x).eval φ
    have sat : Holds (raise s d) g := by
      rw [raise_iff]
      intro j
      simpa only [g,hp,Pattern.eval,tag] using input j
    have a := (response_iff s d g).mp ((ok none).2 g ⟨φ,fun _ => rfl⟩ sat) i
    simpa only [g,Function.comp_apply,nodes,tag,List.length_replicate] using congrArg Tree.nodes a
  · simpa only [second,hp,Pattern.eval,tag] using high i

/-- A word that commutes with each test tag passes the extra row. -/
theorem accepts {w : Fin n → List (Letter rank)} (ok : Fits s w e)
    (commute : ∀ i, w i ++ tag s d i = tag s d i ++ w i) :
    Answers (pre s d e) (post s d) (family s w) := by
  intro b
  cases b with
  | some b => exact (example_iff ..).mpr ok b
  | none =>
    refine ⟨⟨_,points s w (fun i => applyWord (tag s d i) s.base),(raise_iff ..).mpr ?_⟩,?_⟩
    · simp [point]
    · intro g val up
      refine (response_iff ..).mpr (fun i => ?_)
      rw [(val i).2,(val i).1,(raise_iff ..).mp up,← apply_append,commute,apply_append]

end JCA.Tandem.Growth
