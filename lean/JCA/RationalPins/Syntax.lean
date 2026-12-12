import JCA.RationalTrees.Network
import JCA.RationalReplay.Spec

namespace JCA.RationalTrees.Pins
open RationalReplay
variable {X Y : Type}

abbrev Form (X Y : Type) := Pin (arity (X := X)) Y

def tagPin (m : Monitor X) (b : Bool) (i : Idx) : Form X Y :=
  ⟨.tag m b i,fun j => nomatch j⟩

def leafPin (m : Monitor X) (b : Bool) (i : Idx) : Form X Y :=
  ⟨.payload m b i,fun j => nomatch j⟩

def clockPin (m : Monitor X) (b : Bool) (i : Idx) : Form X Y :=
  ⟨.clock m b i,fun j => nomatch j⟩

def atomPin : Form X Y := ⟨.atom,fun j => nomatch j⟩
def nilPin : Form X Y := ⟨.nil,fun j => nomatch j⟩

variable (stamp exit : Monitor X → Idx → Y)

def localPins (m : Monitor X) : Port → Form X Y × Form X Y
  | .tag i j _ => (tagPin m false i,tagPin m true j)
  | .clock i j _ =>
    (clockPin m false i,if up i j then ⟨.tick,fun _ => (clockPin m true j).term⟩
      else clockPin m true j)
  | .payload i j _ => (leafPin m false i,leafPin m true j)
  | .grow i j _ => (leafPin m false i,⟨.fork,fun _ => (leafPin m true j).term⟩)
  | .cross j _ => (atomPin,leafPin m true j)
  | .stop j => (nilPin,⟨.cons,four (tagPin m true j).term
      (.hole (stamp m j)) (.hole (exit m j)) nilPin.term⟩)

/-- False denotes the first compiled row. Flip interchanges the roles
    of the two rows for this monitor. -/
def pin (b : Bool) (m : Monitor X) (p : Port) : Form X Y :=
  let pins := swapIf m.flip (localPins stamp exit m p)
  if b then pins.2 else pins.1

def observe (m : Monitor X) (v w : Y → T X) := if m.flip then v else w

theorem local_val (m : Monitor X) (p : Port) (v w : Y → T X) (s : Trace X)
    (hs : ∀ i, w (stamp m i) = s.stamp i) (he : ∀ i, w (exit m i) = s.exit i) :
    ((localPins stamp exit m p).1.val v,(localPins stamp exit m p).2.val w) =
      localPair m s p := by
  cases p with
  | tag | payload | cross => rfl
  | clock i j h =>
    rw [localPins,localPair]
    split <;> rfl
  | grow =>
    refine Prod.ext rfl ?_
    simp only [localPins,localPair,Pin.val]
    apply congrArg (Rational.Tree.node _)
    funext i
    simp [fork,localPins,Pin.val,Pin.term,leafPin,Rational.eval,leaf]
    rfl
  | stop j =>
    refine Prod.ext rfl ?_
    simp only [localPins,localPair,Pin.val]
    apply congrArg (Rational.Tree.node _)
    funext i
    simp only [localPins,Pin.val,cons,four]
    split
    · rfl
    · split
      · exact hs j
      · split
        · exact he j
        · rfl

theorem pin_pair (m : Monitor X) (p : Port) (v w : Y → T X) (s : Trace X)
    (hs : ∀ i, observe m v w (stamp m i) = s.stamp i)
    (he : ∀ i, observe m v w (exit m i) = s.exit i) :
    ((pin stamp exit false m p).val v,(pin stamp exit true m p).val w) = pair m s p := by
  cases eq : m.flip with
  | false =>
    simp only [pin,pair,swapIf,eq,observe,Bool.false_eq_true,if_true,if_false] at *
    exact local_val stamp exit m p v w s hs he
  | true =>
    simp only [pin,pair,swapIf,eq,observe,Bool.false_eq_true,if_true,if_false] at *
    exact congrArg Prod.swap (local_val stamp exit m p w v s hs he)

end JCA.RationalTrees.Pins
