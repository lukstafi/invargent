import JCA.Twice.Inspect

namespace JCA.Twice
open Words PairWords Wire
variable {A S B : Type} {rank : S → Nat} {m k n : Nat}
    (s : Signature rank) (b : Letter rank) (ne : s.g ≠ b) (mono : Monadic.Mono rank)

include ne mono in
theorem observe {H : Type} {E : Constraint rank (Wire n ⊕ H)}
    (h : Answers (fun _ : Unit => meet rank n) (fun _ => pins s b n) (projects E))
    {v} (sat : projects E v) (high : High s v) :
    ∃ w, Read s b v w ∧ ∀ i, ∃ x, ∀ a, projects E a →
      a x = applyWord (w i) (low s b i) := by
  obtain ⟨Q,pres⟩ := presents_of_sat sat
  rw [pres.eq] at sat h
  have ok : Answers (pre ([] : Clause rank n)) (post s b n) (inst Q) := by
    intro row
    cases row
    · exact h ()
    · exact ⟨⟨v,sat,by simp [pre,Holds]⟩,by simp [post,Holds]⟩
  obtain ⟨p,hp,t⟩ := extract s b ne ok high sat
  obtain ⟨w,hw⟩ := t.shape ne mono
  obtain ⟨φ,hv⟩ := sat
  refine ⟨w,⟨fun i j => ?_⟩,?_⟩
  case refine_2 =>
    intro i
    obtain ⟨u,no⟩ := t.grounded ne mono i
    have g : whole Q i u = Pattern.lift (applyWord (w i) (low s b i)) := by
      rcases hw i u with hit | ⟨k,eq⟩
      · exact hit
      · exact (no (p i k) (by rw [eq,Monadic.in_word]; rfl)).elim
    refine ⟨u.elim (z i) (y i),fun a ha => ?_⟩
    obtain ⟨ρ,e⟩ := (pres _).mp ha
    have e' : Q (u.elim (z i) (y i)) = whole Q i u := by cases u <;> rfl
    rw [e,e',g,Pattern.eval_lift]
  have shape := hw i (some j)
  rw [whole] at shape
  rcases shape with g | ⟨a,e⟩
  · left
    rw [hv,g,Pattern.eval_lift]
  · exact .inr ⟨a,by rw [hv,e,eval_spell,hv,hp]⟩

include ne mono in
theorem recover {P : Wire n → Pattern rank B}
    (high : ∀ v, inst P v → High s v) (yes : Example s b P) :
    ∃ v w, inst P v ∧ Read s b v w := by
  obtain ⟨H,E,h,v,sat,instanceP⟩ := yes
  obtain ⟨w,read,_⟩ := observe s b ne mono h sat (high v instanceP)
  exact ⟨v,w,instanceP,read⟩

namespace Table
variable (f : A → Nat) (t : Table A m k)
    (inj : ∀ {x y}, f x = f y → x = y)
include ne

theorem changes (v) (ok : inst (pattern s b f t) v) : High s v := by
  obtain ⟨θ,e⟩ := ok
  rw [funext e]
  exact high_markers s b t.gates (draw θ) ne (protocol s b f t θ).atH

include mono inj in
theorem backward (yes : Example s b (pattern s b f t)) : t.Yes := by
  obtain ⟨v,w,⟨θ,hv⟩,read⟩ := recover s b ne mono (changes s b ne f t) yes
  have defn : v = witness s b f t θ := funext hv
  subst v
  have p := protocol s b f t θ
  refine ⟨fun i => Code.decode s b f (w (base k i)),solutions p read ne inj,?_⟩
  intro i a mark
  obtain ⟨l,_,eq⟩ := base_menu s b p read i (Twice.port _)
  rw [literal_at s b f t θ i mark] at eq
  have same := PairWords.unique s b ne (x := .link (base k i) (extent m k)) eq
  subst l
  rw [← right_cancel _ eq]
  exact Code.decode_encode s b f ne inj a

end Table
end JCA.Twice
