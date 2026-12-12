import JCA.RationalPins.Heads

namespace JCA.RationalTrees.Pins
variable {X Y : Type}

/-- The two roots and the first child on the local right recover
    the monitor and port. This never inspects a variable field. -/
def inspect (x : T X × T X) := (x.1.val [],x.2.val [],x.2.val [0])

theorem local_distinct {m n : Monitor X} {p q : Port} {s t : Trace X}
    (eq : localPair m s p = localPair n t q) : m = n ∧ p = q := by
  have h := congrArg inspect eq
  clear eq
  cases p <;> cases q <;>
    simp only [localPair] at h <;>
    (try split at h) <;> (try split at h) <;>
    simp [inspect,tag,zero,tick,leaf,fork,cons,four,atom,nil,
      Rational.Tree.node,Rational.layer,arity] at h <;> simp_all

variable (stamp exit : Monitor X → Idx → Y)

theorem distinct (v w : Y → T X) {m n : Monitor X} {p q : Port}
    (eq : ((pin stamp exit false m p).val v,(pin stamp exit true m p).val w) =
      ((pin stamp exit false n q).val v,(pin stamp exit true n q).val w)) :
    m = n ∧ p = q := by
  have top : (pin stamp exit false m p).head = (pin stamp exit false n q).head :=
    (Rational.Tree.node.inj (congrArg Prod.fst eq)).1
  have same : m.flip = n.flip :=
    (phase stamp exit m p).symm.trans ((congrArg second top).trans (phase stamp exit n q))
  rw [read_pair,read_pair,pair,pair,same] at eq
  unfold swapIf at eq
  split at eq
  · exact local_distinct (congrArg Prod.swap eq)
  · exact local_distinct eq

end JCA.RationalTrees.Pins
