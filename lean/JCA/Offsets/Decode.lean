import JCA.Offsets.Rows

namespace JCA.Offsets
open Words Pattern Wire Tandem.Growth
variable {S H : Type} {rank : S → Nat} {n : Nat} (s : Signature rank)
    {sample low : Clause rank n} {P : Wire n → Pattern rank H}

theorem seenBy {w : Labels n} (ok : Answers (preBy s w sample) (post s low) (inst P))
    {i : Fin n} {j : Port n} {q} (atMarker : P (marker i j) = hole q) :
    (∃ x, occurs q (P (z x))) ∨ ∃ x u, occurs q (P (copy x u)) := by
  classical
  obtain ⟨v,⟨θ,hv⟩,h⟩ := (ok false).1
  apply Classical.byContradiction
  intro miss
  let ρ (a) := if a = q then s.tip else θ a
  let u := fun x => (P x).eval ρ
  have stable (x) (no : ¬ occurs q (P x)) : u x = v x := by
    rw [hv]
    exact congr_eval _ fun b hit => if_neg (show b ≠ q from fun eq => no (eq ▸ hit))
  have still : Holds (meet rank n) u := by
    rw [meet_iff]
    intro a b
    rw [stable (copy a b) (fun r => miss (.inr ⟨a,b,r⟩)),(meet_iff _).mp h,
      stable (z a) (fun r => miss (.inl ⟨a,r⟩))]
  have out := (ok false).2 u ⟨ρ,fun _ => rfl⟩ still
  have bad := (pins_iff ..).mp ((both ..).mp out).1 i j
  exact s.distinct (by simpa [u,atMarker,Pattern.eval,ρ] using bad.symm)

theorem seen (ok : Answers (pre s sample) (post s low) (inst P))
    {i : Fin n} {j : Port n} {q} (atMarker : P (marker i j) = hole q) :
    (∃ x, occurs q (P (z x))) ∨ ∃ x u, occurs q (P (copy x u)) := seenBy s (w := tag) ok atMarker

def change (a b : Tree rank) : Int := b.nodes - (a.nodes : Int)

theorem effect (mono : Monadic.Mono rank) (p : Pattern rank H) {x} (hit : occurs x p)
    (θ φ : H → Tree rank) :
    change (θ x) (φ x) = change (p.eval θ) (p.eval φ) := by
  obtain ⟨w,rfl⟩ := chain mono hit
  simp only [change,eval_spell,Pattern.eval,nodes]
  omega

/-- The two witnesses force an arithmetic covering condition. Alternate
    decoders can exploit equalities between translates before counting hits. -/
theorem coverage {w : Labels n} (pos : ∀ i j, 0 < w i j) (mono : Monadic.Mono rank) {B : Type} {E : Constraint rank (Wire n ⊕ B)}
    (answer : Answers (preBy s w sample) (post s low) (projects E))
    {a} (sat : projects E a) (d : Holds (meet rank n) a) :
    ∃ b, Holds low a ∧ Holds sample b ∧
      ∀ i j, (∃ x, change s.base (b (h i)) + w i j = change (a (z x)) (b (z x))) ∨
        ∃ x u, change s.base (b (h i)) + w i j = change (a (z x)) (b (y x)) + w x u := by
  obtain ⟨b,sat',e⟩ := (answer true).1
  obtain ⟨Q,pres⟩ := presents_of_sat sat
  rw [pres.eq] at sat sat' answer
  obtain ⟨pins,lo⟩ := (both ..).mp ((answer false).2 a sat d)
  obtain ⟨both',ex⟩ := (both ..).mp e
  obtain ⟨large,shift⟩ := (both ..).mp both'
  obtain ⟨θ,ha⟩ := sat
  obtain ⟨φ,hb⟩ := sat'
  refine ⟨b,lo,ex,fun i j => ?_⟩
  let v := change s.base (b (h i))
  have first := (pins_iff ..).mp pins i j
  have second := (upBy_iff ..).mp large i j
  have bare : ∃ q, Q (marker i j) = hole q := by
    rw [ha] at first
    obtain ⟨k,eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (pos i j))
    rw [hb,power,eq,List.replicate_succ,applyWord] at second
    cases t : Q (marker i j) with
    | hole q => exact ⟨q,rfl⟩
    | node f args =>
      rw [t] at first second
      exact (s.diff ((Tree.node.inj first).1.symm.trans (Tree.node.inj second).1)).elim
  obtain ⟨q,here⟩ := bare
  have val : v + w i j = change (θ q) (φ q) := by
    rw [ha,here,Pattern.eval] at first
    rw [hb,here,Pattern.eval] at second
    simp only [v,change,first,second,nodes,power,List.length_replicate]
    omega
  rcases seenBy s answer here with ⟨x,hit⟩|⟨x,u,hit⟩
  · left
    exact ⟨x,by rw [val,effect mono _ hit]; rw [ha,hb]⟩
  · right
    refine ⟨x,u,?_⟩
    rw [val,effect mono _ hit,← ha,← hb,(meet_iff _).mp d,(downBy_iff ..).mp shift]
    simp only [change,nodes,power,List.length_replicate]
    omega

/-- In the second witness the input and output lengths differ by
    exactly the datum length from the first witness, excluding its leaf. -/
theorem readoutBy {w : Labels n} (fresh : Fresh w) (mono : Monadic.Mono rank) {B : Type} {E : Constraint rank (Wire n ⊕ B)}
    (answer : Answers (preBy s w sample) (post s low) (projects E))
    {a} (sat : projects E a) (d : Holds (meet rank n) a) :
    ∃ b, Holds low a ∧ Holds sample b ∧
      ∀ i, (b (y i)).nodes + 1 = (a (z i)).nodes + (b (h i)).nodes := by
  obtain ⟨b,lo,ex,all⟩ := coverage s fresh.pos mono answer sat d
  refine ⟨b,lo,ex,fun i => ?_⟩
  have hit := fresh.cover i (change s.base (b (h i)))
    (fun x => change (a (z x)) (b (z x))) (fun x => change (a (z x)) (b (y x))) (all i)
  simp only [change,base_size] at hit
  omega

theorem readout (mono : Monadic.Mono rank) {B : Type} {E : Constraint rank (Wire n ⊕ B)}
    (answer : Answers (pre s sample) (post s low) (projects E))
    {a} (sat : projects E a) (d : Holds (meet rank n) a) :
    ∃ b, Holds low a ∧ Holds sample b ∧
      ∀ i, (b (y i)).nodes + 1 = (a (z i)).nodes + (b (h i)).nodes := readoutBy s (fresh_tag n) mono answer sat d

theorem decodeBy {w : Labels n} (fresh : Fresh w) (mono : Monadic.Mono rank) (ok : HasAnswer (preBy s w sample) (post s low)) :
    ∃ a b, Holds low a ∧ Holds sample b ∧
      ∀ i, (b (y i)).nodes + 1 = (a (z i)).nodes + (b (h i)).nodes := by
  obtain ⟨B,E,answer⟩ := ok
  obtain ⟨a,sat,d⟩ := (answer false).1
  exact ⟨a,readoutBy s fresh mono answer sat d⟩

theorem decode (mono : Monadic.Mono rank) (ok : HasAnswer (pre s sample) (post s low)) :
    ∃ a b, Holds low a ∧ Holds sample b ∧
      ∀ i, (b (y i)).nodes + 1 = (a (z i)).nodes + (b (h i)).nodes := decodeBy s (fresh_tag n) mono ok

end JCA.Offsets
