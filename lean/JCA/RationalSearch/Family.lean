import JCA.RationalSearch.Visit

/- The number of implications need not be two for the upper bound.
   Reuse exactly one presentation at each trial, and check every row
   separately for activation and entailment. -/
namespace JCA.RationalSearch.Family
open RationalReplay
variable {S X I H : Type} {rank : S → Nat}

def Accepts (D C : I → Constraint rank X) (E : Constraint rank (X ⊕ H)) :=
  ∀ i, Satisfies (D i) (C i) (Rational.projects E)

def Answer (D C : I → Constraint rank X) :=
  ∃ (H : Type) (E : Constraint rank (X ⊕ H)), Accepts D C E

variable (ss : Cover S) (xs : Cover X) (is : Cover I) (D C : I → Constraint rank X)

theorem numbered_answer (h : Answer D C) :
    ∃ (n : Nat) (t : Trial rank X n),
      Accepts D C (Rational.Presentation.system xs.items (present t)) := by
  by_cases has : Nonempty I
  · obtain ⟨i⟩ := has
    obtain ⟨B,E,ok⟩ := h
    obtain ⟨v,sat,_⟩ := (ok i).1
    obtain ⟨J,P,eq⟩ := Rational.present_of_sat xs.items xs.complete sat
    obtain ⟨t,e⟩ := numbered P
    refine ⟨_,t,?_⟩
    have same : Rational.projects (Rational.Presentation.system xs.items (present t)) =
        Rational.projects E := by
      funext w
      exact propext ((Rational.Presentation.correct xs.items (present t) xs.complete w).trans
        ((e w).trans (eq w).symm))
    intro j
    rw [same]
    exact ok j
  · exact ⟨1,((fun _ => 0),fun _ => .inl 0),fun i => (has ⟨i⟩).elim⟩

variable [DecidableEq X] [DecidableEq S] (A : Alphabet S)

def verify [DecidableEq H] (E : Constraint rank (X ⊕ H)) :=
  is.items.all fun i => fastTest A (E ++ lift H (D i)) (lift H (C i))

theorem verify_iff [DecidableEq H] (E : Constraint rank (X ⊕ H)) :
    verify is D C A E = true ↔ Accepts D C E := by
  simp only [verify,List.all_eq_true,is.complete,true_implies,fastTest_iff,← row_iff,Accepts]

def stage (n : Nat) : Option (Constraint rank (X ⊕ (Fin n ⊕ Fin n))) :=
  let choices := (range n).sum (layers rank ss n)
  let trial := fun t : Trial rank X n => Rational.Presentation.system xs.items (present t)
  visit (range n).items xs.items.length fun names =>
    let root := fun x => names ⟨xs.number x,xs.number_lt x⟩
    visit choices.items n fun states =>
      Option.guard (fun E => verify is D C A E = true) (trial (root,states))

theorem stage_eq (n : Nat) :
    stage ss xs is D C A n =
      ((trials rank ss xs n).items.map (fun t => Rational.Presentation.system xs.items
        (present t))).find? (verify is D C A) := by
  simp only [stage,visit_eq,trials,tables,first_flat,List.findSome?_map,
    List.find?_eq_findSome?_guard]
  rfl

theorem stage_sound {n : Nat} {E : Constraint rank (X ⊕ (Fin n ⊕ Fin n))}
    (hit : stage ss xs is D C A n = some E) : Accepts D C E := by
  rw [stage_eq] at hit
  exact (verify_iff ..).mp (List.find?_some hit)

theorem stage_iff :
    (∃ n, (stage ss xs is D C A n).isSome = true) ↔ Answer D C := by
  constructor
  · rintro ⟨n,success⟩
    obtain ⟨E,e⟩ := Option.isSome_iff_exists.mp success
    exact ⟨_,E,stage_sound ss xs is D C A e⟩
  · intro h
    obtain ⟨n,t,ok⟩ := numbered_answer xs D C h
    refine ⟨n,?_⟩
    rw [stage_eq,List.find?_isSome]
    exact ⟨_,List.mem_map.mpr ⟨t,(trials _ _ _ _).complete _,rfl⟩,
      (verify_iff is D C A _).mpr ok⟩

end JCA.RationalSearch.Family
