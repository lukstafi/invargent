import JCA.Groups.Rows

namespace JCA.Groups
open Words Pattern Wire
variable {S H : Type} {rank : S → Nat} {n : Nat} (s : Signature rank) (b : Letter rank)
    {sample low : Clause rank n} {P : Wire n → Pattern rank H}

theorem extract (ok : Answers (pre s b sample) (post s low) (inst P)) :
    ∃ p : Ports n H, (∀ i j, P (h i j) = hole (p i j)) ∧
      Tests s p (P ∘ z) (fun i j => P (y i j)) := by
  obtain ⟨v,⟨θ,ev⟩,meet⟩ := (ok none).1
  obtain ⟨u,⟨φ,eu⟩,up⟩ := (ok (some false)).1
  obtain ⟨r,⟨ψ,er⟩,tagged⟩ := (ok (some true)).1
  have small := (pins_iff s v).mp (((both ..).mp ((ok none).2 v ⟨θ,ev⟩ meet)).1)
  have large := (grouped_iff s u).mp up
  have tag := (tags_iff s b r).mp ((both ..).mp tagged).1
  have bare (i : Fin n) (j : Port i) : ∃ q, P (h i j) = hole q := by
    have l := small i j
    have a := large i j
    rw [ev] at l
    rw [eu,signal,List.replicate_succ,applyWord] at a
    cases e : P (h i j) with
    | hole q => exact ⟨q,rfl⟩
    | node f xs =>
      rw [e] at l a
      exact (s.diff ((Tree.node.inj l).1.symm.trans (Tree.node.inj a).1)).elim
  let p : Ports n H := fun i j => (bare i j).choose
  have hp (i j) : P (h i j) = hole (p i j) := (bare i j).choose_spec
  refine ⟨p,hp,⟨?_,⟨θ,?_⟩,?_,⟨φ,?_⟩,?_⟩⟩
  · intro i j k e
    have a := tag i j
    have c := tag i k
    rw [er,hp,Pattern.eval,e] at a
    rw [er,hp,Pattern.eval] at c
    exact Fin.ext (Nat.succ.inj (label_inj s b i (a.symm.trans c)))
  · simpa only [ev,Function.comp_apply] using (meet_iff v).mp meet
  · intro ρ demand i j
    let g := fun c => (P c).eval ρ
    have out := (ok none).2 g ⟨ρ,fun _ => rfl⟩ ((meet_iff g).mpr demand)
    simpa only [g,hp,Pattern.eval] using (pins_iff s g).mp ((both ..).mp out).1 i j
  · simpa only [eu,hp,Pattern.eval] using large
  · intro ρ up
    let g := fun c => (P c).eval ρ
    have test : Holds (grouped s n) g := (grouped_iff ..).mpr (by simpa [g,hp,Pattern.eval])
    exact (agree_iff g).mp ((ok (some false)).2 g ⟨ρ,fun _ => rfl⟩ test)

def base (w : Fin n → List (Letter rank)) : Wire n → Tree rank
  | z i | y i _ => applyWord (w i) s.base
  | h _ _ => s.base

/-- At the sample an output may still be using an extra input of
    its own group. The product equations will rule that out. -/
theorem decode (mono : Monadic.Mono rank)
    (ok : HasAnswer (pre s b sample) (post s low)) :
    ∃ w v, Holds low (base s w) ∧ Holds (tags s b n) v ∧ Holds sample v ∧
      ∀ i, ∃ j, v (y i 0) = applyWord (w i) (v (h i j)) := by
  obtain ⟨B,E,ok⟩ := ok
  obtain ⟨v,sat,e⟩ := (ok none).1
  obtain ⟨Q,pres⟩ := presents_of_sat sat
  rw [pres.eq] at ok sat
  obtain ⟨θ,ev⟩ := sat
  obtain ⟨p,hp,t⟩ := extract s b ok
  obtain ⟨w,read⟩ := Classical.skolem.mp (t.read mono)
  obtain ⟨a,l⟩ := (both ..).mp ((ok none).2 v ⟨θ,ev⟩ e)
  have pins := (pins_iff ..).mp a
  have zval (i) : v (z i) = applyWord (w i) s.base := by
    obtain ⟨j,yj⟩ := read i
    have hi := pins i j
    rw [ev,hp,Pattern.eval] at hi
    rw [← (meet_iff v).mp e i 0,ev,yj,eval_spell,Pattern.eval,hi]
  have eq : v = base s w := by
    funext c
    cases c with
    | z i => exact zval i
    | h i j => exact pins i j
    | y i j => exact ((meet_iff v).mp e i j).trans (zval i)
  obtain ⟨u,⟨ρ,eu⟩,up⟩ := (ok (some true)).1
  obtain ⟨tagged,seen⟩ := (both ..).mp up
  refine ⟨w,u,by rwa [← eq],tagged,seen,fun i => ?_⟩
  obtain ⟨j,yj⟩ := read i
  exact ⟨j,by rw [eu,yj,eval_spell,eu,hp]⟩

end JCA.Groups
