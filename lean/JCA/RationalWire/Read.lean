import JCA.RationalWire.Separate
import JCA.RationalTransfer.Restrict

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

variable {p : Bool → PinsFor X Q} {xs : Binary.Cover X} {qs : Binary.Cover Q}
    {C : Bool → System X (Q ⊕ X)}

def Observations (p : Bool → PinsFor X Q) (C : Bool → System X (Q ⊕ X)) :=
  ∃ v w, (∀ x, Old (v x)) ∧ (∀ x, Old (w x)) ∧
    Row (p false) (C false) v ∧ Row (p true) (C true) w ∧
    ∀ x, GeneratedF (ports (p false) v) (ports (p true) w) (v x) (w x)

/-- Contract required of the rational monitor. It suffices to
    recognize finiteness of the two base observations. -/
def Detects (X : Type) :=
  ∀ {Y : Type} {l r : Y → T X} {v w : X → T X} {tr : Monitor X → Trace X},
    SoundPorts l r tr → (∀ m, Check (Generated l r) m (watch v w m) (tr m)) →
      ∀ x, Old (v x) ∧ Old (w x)

theorem reduce {v w : Val X} {a b : T X}
    (gen : Generated (values p false v) (values p true w) a b)
    (l : Old a) (r : Old b) : GeneratedF (ports (p false) (data v)) (ports (p true) (data w)) a b := by
  apply RationalTransfer.restrict _ gen l r
  rintro (q|⟨m,t⟩) x y
  · exact ⟨q,base_port _ _ _ _,base_port _ _ _ _⟩
  · exact (Pins.exclude_old stamp exit m t v w ⟨x,y⟩).elim

theorem read (det : Detects X) (ok : Admissible p)
    (yes : compile xs qs p C) : Observations p C := by
  obtain ⟨v,w,left,right,gen⟩ :=
    RationalReplay.forward Letter.atom rfl (roster xs qs).items (internals xs).items
      (roster xs qs).complete (internals xs).complete (first_phase ok)
      (fun v w => separated v w ok) yes
  obtain ⟨a,c⟩ := (output_iff _ _ _ _ _).mp left
  obtain ⟨b,d⟩ := (output_iff _ _ _ _ _).mp right
  have finite := det (v := data v) (w := data w) (allowed v w ok) (check_of c d gen)
  exact ⟨data v,data w,fun x => (finite x).1,fun x => (finite x).2,a,b,
    fun x => reduce (p := p) (v := v) (w := w) (gen (.inl x)) (finite x).1 (finite x).2⟩

end JCA.RationalWire
