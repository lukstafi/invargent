import JCA.BinaryCode.Wide.Correct

namespace JCA.BinaryCode
open RationalReplay

variable {S X Q : Type} {r : S → Nat}

namespace Code
variable (K : Code r)

@[simp] theorem decode_encode (t : Rational.Tree r) : K.decode (K.encode t) = t := by
  apply Rational.Tree.bisim (fun a b => a = K.decode (K.encode b)) _ rfl
  rintro _ u rfl
  obtain ⟨g,args,rfl⟩ := Rational.Tree.cases u
  rw [encode_node,decode_node]
  exact ⟨g,_,_,rfl,rfl,fun _ => rfl⟩

theorem encode_inj {t u : Rational.Tree r} (eq : K.encode t = K.encode u) : t = u := by
  simpa using congrArg K.decode eq

theorem generated_iff {l u : Q → Pin r X}
    (opp : ∀ q, K.stop (l q).head ≠ K.stop (u q).head)
    (v w : X → Rational.Tree r) (x y : Rational.Tree r) :
    Generated (ports (K.side l u) (K.encode ∘ v)) (ports (K.side u l) (K.encode ∘ w))
        (K.encode x) (K.encode y) ↔ Generated (ports l v) (ports u w) x y := by
  constructor
  · intro h
    simpa only [Function.comp_def,decode_encode] using K.generated opp _ _ h
  · exact Template.generated K.template
      (fun q => (K.encode_slot l u v w q (opp q)).generated)

end Code

namespace Branching
variable (L : Branching r)

@[simp] theorem decode_encode (t : B) : L.decode (L.encode t) = t := by
  apply Rational.Tree.bisim (fun a b => a = L.decode (L.encode b)) _ rfl
  rintro _ u rfl
  obtain ⟨g,args,rfl⟩ := Rational.Tree.cases u
  rw [encode_node,decode_build]
  exact ⟨g,_,_,rfl,rfl,fun _ => rfl⟩

theorem encode_inj {t u : B} (eq : L.encode t = L.encode u) : t = u := by
  simpa using congrArg L.decode eq

theorem generated_iff (l u : Q → Pin bit X) (v w : X → B) (x y : B) :
    Generated (ports (L.pin ∘ l) (L.encode ∘ v)) (ports (L.pin ∘ u) (L.encode ∘ w))
        (L.encode x) (L.encode y) ↔ Generated (ports l v) (ports u w) x y := by
  constructor
  · intro h
    simpa only [Function.comp_def,decode_encode] using L.generated h
  · intro h
    apply Template.generated L.template _ h
    intro q
    change Generated _ _ (L.encode (ports l v q)) (L.encode (ports u w q))
    rw [← L.encode_port,← L.encode_port]
    exact (GeneratedF.slot q).generated

end Branching
end JCA.BinaryCode
