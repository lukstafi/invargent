import JCA.Numbered.Rename
import JCA.Programs.Enumerate
import JCA.Programs.Relabel
import JCA.RationalWire.Infinite

namespace JCA.Numbered
open RationalWire RationalReplay
variable {S X Y H : Type} {r : S → Nat}

abbrev Question (r : S → Nat) := Σ n, Plain r (Fin n)

def finite (P : Plain r X) := HasAnswer (fun b => [P.D b]) (fun b => [P.C b])
def rational (q : Question r) := q.2.Yes
def infinite (q : Question r) := q.2.Unrestricted

variable (xs : Binary.Cover X) [DecidableEq X]

def roster : Binary.Cover X :=
  let rs := Programs.Fixed.enumerate xs
  ⟨rs.items,rs.complete⟩

theorem position_get (i : Fin (roster xs).items.length) :
    (roster xs).position ((roster xs).items.get i) = i :=
  (Programs.Fixed.enumerate xs).index_inj ((roster xs).get_position _)

def number (P : Plain r X) : Question r :=
  ⟨_,relabel (roster xs).position P⟩

theorem rational_iff (P : Plain r X) : rational (number xs P) ↔ P.Yes :=
  relabel_iff (roster xs).position (roster xs).items.get (roster xs).get_position
    (position_get xs) P

theorem infinite_iff (P : Plain r X) : infinite (number xs P) ↔ P.Unrestricted :=
  (number xs P).2.same.trans ((rational_iff xs P).trans P.same.symm)

theorem finite_iff (P : Plain r X) : finite (number xs P).2 ↔ finite P :=
  Programs.Fixed.relabel_iff (roster xs).position (roster xs).items.get
    (roster xs).get_position xs ⟨List.ofFn id,fun i => List.mem_ofFn.mpr ⟨i,rfl⟩⟩
    (fun b => [P.D b]) (fun b => [P.C b])

end JCA.Numbered
