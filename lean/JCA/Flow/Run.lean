import JCA.TwoRigid.Interface

namespace JCA.Flow
open Chains TwoRigid
variable {C S : Type} (D : Spec C S)

/-- A regular language of records and two leaf substitutions
    present a transition relation between arbitrary trees. -/
inductive Run (D : Spec C S) : Data C → Data C → Prop where
  | refl (x) : Run D x x
  | cons (t : Data C) {z} : D.machine.eval t = D.accept →
      Run D (D.project true t) z → Run D (D.project false t) z

end JCA.Flow
