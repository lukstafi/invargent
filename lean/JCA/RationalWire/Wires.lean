import JCA.RationalTrees.Network
import JCA.RationalReplay.Guarded

namespace JCA.RationalWire
open RationalTrees RationalReplay
variable {X Q Y : Type}

inductive Field where
  | tail | mid | exit | stamp
  deriving DecidableEq

/-- One ordinary coordinate per incidence. The two conclusions
    specify its values at the two observations. -/
inductive Test where
  | forward (i j : Idx) (h : up i j)
  | backward (i j : Idx) (h : down i j)
  | cross (j : Idx) (h : bridge j)
  deriving DecidableEq

abbrev Aux := (Field × Idx) ⊕ Test
abbrev Wire (X : Type) := X ⊕ Monitor X × Aux
abbrev Slots (X Q : Type) := Q ⊕ Monitor X × Port
abbrev Val (X : Type) := Wire X → T X

def field (m : Monitor X) (f : Field) (i : Idx) : Wire X := .inr (m,.inl (f,i))
def test (m : Monitor X) (t : Test) : Wire X := .inr (m,.inr t)
def stamp (m : Monitor X) := field m .stamp
def exit (m : Monitor X) := field m .exit

def extract : Port → Option Test
  | .grow i j h => some (.forward i j h)
  | .tag i j _ => if h : down i j then some (.backward i j h) else none
  | .cross j h => some (.cross j h)
  | _ => none

def tests (ps : Binary.Cover Port) : Binary.Cover Test where
  items := ps.items.filterMap extract
  complete := by
    intro a
    apply List.mem_filterMap.mpr
    cases a with
    | forward i j h => exact ⟨.grow i j h,ps.complete _,rfl⟩
    | backward i j h => exact ⟨.tag i j (.inr h),ps.complete _,by simp [extract,h]⟩
    | cross j h => exact ⟨.cross j h,ps.complete _,rfl⟩

def product (xs : Binary.Cover X) (ys : Binary.Cover Y) : Binary.Cover (X × Y) where
  items := xs.items.flatMap fun x => ys.items.map (x,·)
  complete := by
    rintro ⟨x,y⟩
    exact List.mem_flatMap.mpr ⟨_,xs.complete x,List.mem_map.mpr ⟨_,ys.complete y,rfl⟩⟩

def fields : Binary.Cover Field :=
  ⟨[.tail,.mid,.exit,.stamp],fun f => by cases f <;> simp⟩

def indices : Binary.Cover Idx :=
  ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩

def wires (xs : Binary.Cover X) (ms : Binary.Cover (Monitor X))
    (ps : Binary.Cover Port) : Binary.Cover (Wire X) :=
  xs.sum (product ms ((product fields indices).sum (tests ps)))

def data (v : Val X) := v ∘ Sum.inl

def localTrace (v : Val X) (m : Monitor X) : Trace X where
  tail i := v (field m .tail i)
  mid i := v (field m .mid i)
  exit i := v (exit m i)
  stamp i := v (stamp m i)

def combine (a b : Trace X) : Trace X where
  tail := a.tail
  mid := b.mid
  exit := b.exit
  stamp := b.stamp

def trace (v w : Val X) (m : Monitor X) :=
  if m.flip then combine (localTrace w m) (localTrace v m)
  else combine (localTrace v m) (localTrace w m)

end JCA.RationalWire
