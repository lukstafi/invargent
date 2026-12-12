import JCA.RigidCode.Halting
import JCA.DAG.Input
import JCA.DAG.Machine

namespace JCA.RigidBits
open DAG Chains
variable {X : Type} (L : Codec X)

/-- A preorder tree with a leaf codec. A zero introduces a leaf,
    and a one introduces two consecutive subtrees. -/
def put : Data X → Bits → Bits
  | .leaf x, t => false :: (L.pack x ++ t)
  | .fork a b, t => true :: put a (put b t)

def bits (t : Data X) := put L t []

theorem put_append (p : Data X) (s t : Bits) : put L p (s ++ t) = put L p s ++ t := by
  induction p generalizing s with
  | leaf => simp [put]
  | fork _ _ i j => simp [put,i,j]

theorem put_bits (p : Data X) (t : Bits) : put L p t = bits L p ++ t :=
  put_append L p [] t

theorem bits_leaf (x : X) : bits L (.leaf x) = false :: L.pack x := by simp [bits,put]

theorem bits_fork (x y : Data X) :
    bits L (.fork x y) = true :: (bits L x ++ bits L y) := by
  change true :: put L x (bits L y) = _
  rw [put_bits]

def parse : Nat → Bits → Option (Data X × Bits)
  | 0, _ => none
  | _+1, [] => none
  | _+1, false :: s => (L.read s).map fun p => (.leaf p.1,p.2)
  | k+1, true :: s => do
    let (x,u) ← parse k s
    let (y,t) ← parse k u
    some (.fork x y,t)

theorem parse_sound {k : Nat} {s t : Bits} {p : Data X}
    (hit : parse L k s = some (p,t)) : s = bits L p ++ t := by
  induction k generalizing s t p with
  | zero => contradiction
  | succ k ih =>
    cases s with
    | nil => contradiction
    | cons b s =>
      cases b <;> rw [parse] at hit
      · obtain ⟨⟨i,r⟩,e,h⟩ := Option.map_eq_some'.mp hit
        cases h
        rw [bits_leaf,(L.spec ..).mp e]; rfl
      · obtain ⟨⟨x,u⟩,e,h⟩ := Option.bind_eq_some.mp hit
        obtain ⟨⟨y,v⟩,f,j⟩ := Option.bind_eq_some.mp h
        cases j
        rw [ih e,ih f,bits_fork]
        simp

theorem parse_complete (p : Data X) (t : Bits) {k : Nat} (room : (bits L p).length ≤ k) :
    parse L k (bits L p ++ t) = some (p,t) := by
  induction p generalizing t k with
  | leaf x =>
    rw [bits_leaf] at room ⊢
    cases k with
    | zero => simp at room
    | succ k => simp [parse,(L.spec _ x t).mpr rfl]
  | fork a b fa fb =>
    rw [bits_fork] at room ⊢
    simp only [List.length_cons,List.length_append] at room
    cases k with
    | zero => omega
    | succ k =>
      have left := fa (bits L b ++ t) (k := k) (by omega)
      have right := fb t (k := k) (by omega)
      simp [List.append_assoc,parse,left,right]

def tree : Codec (Data X) where
  pack := bits L
  read s := parse L s.length s
  spec s p t := by
    refine ⟨parse_sound L,?_⟩
    rintro rfl
    exact parse_complete L _ _ (by simp)

def unit : Codec Unit where
  pack _ := []
  read s := some ((),s)
  spec _ _ _ := by simp

def ground := tree unit
def term := tree (Codec.sum unit Codec.bool)

end JCA.RigidBits
