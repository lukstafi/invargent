import JCA.PairWords.Ground

namespace JCA.PairWords
open Words Pattern Wire
open Groups (Port Ports)
variable {S H : Type} {rank : S → Nat} {n : Nat}
    (s : Signature rank) (b : Letter rank) (ne : s.g ≠ b)
    {sample : Clause rank n} {P : Wire n → Pattern rank H}

def whole (P : Wire n → Pattern rank H) : Family n (Pattern rank H)
  | i, none => P (z i)
  | i, some j => P (y i j)

include ne

theorem extract (ok : Answers (pre sample) (post s b n) (inst P))
    {v} (good : High s v) (sat : inst P v) :
    ∃ p : Ports n H, (∀ i j, P (h i j) = hole (p i j)) ∧ Test s b p (whole P) := by
  obtain ⟨g,⟨θ,hg⟩,d⟩ := (ok false).1
  obtain ⟨φ,hv⟩ := sat
  have small := (pins_iff s b g).mp ((ok false).2 g ⟨θ,hg⟩ d)
  have bare (i : Fin n) (j : Port i) : ∃ q, P (h i j) = hole q := by
    obtain ⟨t,e⟩ := good.up i j
    obtain ⟨r,eq⟩ := low_shape s b i
    have lowEq := (small i j).trans eq
    rw [hg] at lowEq
    rw [hv] at e
    cases m : P (h i j) with
    | hole q => exact ⟨q,rfl⟩
    | node a args =>
      rw [m] at lowEq e
      exact (ne (Subtype.ext ((Tree.node.inj e).1.symm.trans (Tree.node.inj lowEq).1))).elim
  let p : Ports n H := fun i j => (bare i j).choose
  have hp (i j) : P (h i j) = hole (p i j) := (bare i j).choose_spec
  refine ⟨p,hp,⟨?_,⟨θ,?_⟩,?_⟩⟩
  · intro i j k e
    apply good.distinct
    rw [hv,hv,hp,hp,e]
  · rintro i (_|j)
    · rfl
    simpa only [whole,hg] using (meet_iff g).mp d i j
  · intro ρ equal i j
    let a := fun x => (P x).eval ρ
    have test := (meet_iff a).mpr (fun x k => equal x (some k))
    have pin := (pins_iff s b a).mp ((ok false).2 a ⟨ρ,fun _ => rfl⟩ test)
    simpa only [a,hp,Pattern.eval] using pin i j

theorem decode (mono : Monadic.Mono rank) (hi : ∀ g, Holds sample g → High s g)
    (ok : HasAnswer (pre sample) (post s b n)) :
    ∃ v w, Holds sample v ∧ Read s b v w := by
  obtain ⟨B,E,answer⟩ := ok
  obtain ⟨v,sat,d⟩ := (answer true).1
  obtain ⟨P,pres⟩ := presents_of_sat sat
  rw [pres.eq] at answer sat
  obtain ⟨p,hp,t⟩ := extract s b ne answer (hi v d) sat
  obtain ⟨w,h⟩ := t.shape ne mono
  obtain ⟨φ,e⟩ := sat
  refine ⟨v,w,d,⟨fun i j => ?_⟩⟩
  have step := h i (some j)
  rw [whole] at step
  rcases step with g | ⟨k,a⟩
  · left
    rw [e,g,eval_lift]
  · exact .inr ⟨k,by rw [e,a,eval_spell,e,hp]⟩

end JCA.PairWords
