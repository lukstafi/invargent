import JCA.RationalWire.Read

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

variable {p : Bool → PinsFor X Q} {xs : Binary.Cover X} {qs : Binary.Cover Q}
    {C : Bool → System X (Q ⊕ X)}

def Supplies (X : Type) :=
  ∀ {v w : X → T X}, (∀ x, Old (v x) ∧ Old (w x)) → ∃ tr, Witness v w tr

theorem promote (p : Bool → PinsFor X Q) (v w : Val X) {a b : T X}
    (gen : GeneratedF (ports (p false) (data v)) (ports (p true) (data w)) a b) :
    GeneratedF (values p false v) (values p true w) a b := by
  induction gen with
  | slot q =>
    rw [← base_port _ false v q,← base_port _ true w q]
    exact GeneratedF.slot (l := values p false v) (r := values p true w) (Sum.inl q)
  | node f a b _ ih => exact .node f a b ih

theorem write (supply : Supplies X) (yes : Observations p C) : compile xs qs p C := by
  obtain ⟨v,w,l,r,a,b,gen⟩ := yes
  obtain ⟨tr,h⟩ := supply (v := v) (w := w) (fun x => ⟨l x,r x⟩)
  let u := fill false v tr
  let z := fill true w tr
  have full := all_ports p u z
  rw [show trace u z = tr from trace_fill ..] at full
  apply RationalReplay.converse (roster xs qs).items (internals xs).items
    (roster xs qs).complete (internals xs).complete (v := u) (w := z)
  · exact (output_iff _ _ _ _ _).mpr ⟨a,tests_fill v tr false⟩
  · exact (output_iff _ _ _ _ _).mpr ⟨b,tests_fill w tr true⟩
  · exact fill_related v w tr (fun x => promote p u z (gen x)) (h _ _ full)

theorem reduction (det : Detects X) (supply : Supplies X) (ok : Admissible p) :
    compile xs qs p C ↔ Observations p C :=
  ⟨read det ok,write supply⟩

end JCA.RationalWire
