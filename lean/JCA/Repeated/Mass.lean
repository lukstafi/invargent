import JCA.Repeated.Source
import JCA.Repeated.Affine

namespace JCA.Repeated.Size
open History Binary Branching Colouring

variable {A B U S : Type} [DecidableEq A] [DecidableEq B] [DecidableEq U]
  {r : S → Nat} (ls : Cover (Label A B U)) (rs : Table (Label A B U))

def mass (t : T B) := cost ls rs (literal (t.map Label.out))

theorem mass_pair (x y : T B) :
    mass ls rs (.pair x y) = charge ls rs + mass ls rs x + mass ls rs y := by
  rw [mass,T.map_pair,literal,binary_cost]; rfl

theorem first_mass {x y : T B} {n : Nat} (h : mass ls rs x = mass ls rs y + n) :
    cost ls rs (Diagram.first x) = cost ls rs (Diagram.first y) + n := by
  simp only [Diagram.first,Diagram.bundle,binary_cost]
  unfold mass at h
  omega

variable {X : Type} (D : Diagram A B U) (as : Cover A) (bs : Cover B) (us : Cover U)
  (P : Padding r) (f : X → T B)

theorem extra {x y : X} {n : Nat}
    (h : mass (letters as bs us) (D.table as us) (f x) =
      mass (letters as bs us) (D.table as us) (f y) + n) :
    let F := (Indexed.build D as bs us P f).family
    written (F.conclusion x) = written (F.conclusion y) + n * r P.f := by
  let R := D.system as bs us
  let s := fun x => Diagram.first (A := A) (U := U) (f x)
  let L := catalog (letters as bs us) (D.table as us)
  have grows : count (L := L) (s x) = count (L := L) (s y) + n :=
    first_mass _ _ h
  change written (R.row P (s x) D.second).conclusion =
    written (R.row P (s y) D.second).conclusion + _
  rw [written_row,written_row,grows,← Nat.add_assoc _ _ n,Nat.add_mul _ n]
  omega

end JCA.Repeated.Size
