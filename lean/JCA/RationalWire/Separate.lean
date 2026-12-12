import JCA.RationalWire.Compiler
import JCA.RationalPins.Separate

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

structure Admissible (p : Bool → PinsFor X Q) : Prop where
  head : ∀ q, (p false q).head ≠ (p true q).head
  atom : ∀ b v q, HasAtom (ports (p b) v q)
  unique : ∀ v w {q r}, ports (p false) v q = ports (p false) v r →
    ports (p true) w q = ports (p true) w r → q = r

abbrev side (p : Bool → PinsFor X Q) (b : Bool) := assignment (p b) b
abbrev values (p : Bool → PinsFor X Q) (b : Bool) := ports (side p b)

variable (p : Bool → PinsFor X Q) (v w : Val X)

theorem pair_eq (m : Monitor X) (t : Port) :
    (values p false v (.inr (m,t)),values p true w (.inr (m,t))) = pair m (trace v w m) t := by
  apply Pins.pin_pair stamp exit m t v w
  · intro j; unfold trace Pins.observe; split <;> rfl
  · intro j; unfold trace Pins.observe; split <;> rfl

theorem all_ports : AllPorts (values p false v) (values p true w) (trace v w) :=
  fun m t => ⟨.inr (m,t),pair_eq p v w m t⟩

variable {p} (ok : Admissible p)
include ok

theorem first_phase (x : Slots X Q) : (side p false x).head ≠ (side p true x).head := by
  rcases x with q|⟨m,t⟩
  · exact ok.head q
  · exact Pins.heads stamp exit m t

theorem original (q : Q) (b : Bool) : HasAtom (values p b v (.inl q)) := by
  rw [values,side,base_port]
  exact ok.atom _ _ _

theorem allowed : SoundPorts (values p false v) (values p true w) (trace v w) := by
  rintro (q|⟨m,t⟩)
  · exact .inl ⟨original v ok q false,original w ok q true⟩
  · exact .inr ⟨m,t,pair_eq p v w m t⟩

theorem separated (x y : Slots X Q) (a : values p false v x = values p false v y)
    (b : values p true w x = values p true w y) : x = y := by
  rcases x with q|⟨m,t⟩ <;> rcases y with r|⟨n,u⟩
  · simp only [values,side,base_port] at a b
    exact congrArg Sum.inl (ok.unique _ _ a b)
  · apply False.elim
    apply Pins.separate stamp exit n u v w
    exact ⟨(congrArg HasAtom a).mp (original v ok q false),(congrArg HasAtom b).mp (original w ok q true)⟩
  · apply False.elim
    apply Pins.separate stamp exit m t v w
    exact ⟨(congrArg HasAtom a).mpr (original v ok r false),(congrArg HasAtom b).mpr (original w ok r true)⟩
  · obtain ⟨rfl,rfl⟩ := Pins.distinct stamp exit v w (m := m) (n := n)
      (p := t) (q := u) (Prod.ext a b)
    rfl

end JCA.RationalWire
