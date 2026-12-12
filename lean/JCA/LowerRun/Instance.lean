import JCA.LowerRun.Meter
import JCA.Words.Reduction

namespace JCA.LowerRun
open Words DAG

variable {S : Type} {rank : S → Nat} {n : Nat}

abbrev Pair (rank : S → Nat) (n : Nat) :=
  Constraint rank (Fin n) × Constraint rank (Fin n)

/-- The array stores the equations themselves. Both lists of indices
    are explicit, including any unused coordinates. -/
structure Instance (rank : S → Nat) where
  n : Nat
  coordinates : List (Fin n)
  rows : Array (Pair rank n)
  order : List (Fin rows.size)
  full : coordinates = indices n
  all : order = indices rows.size

namespace Instance
variable (p : Instance rank)

def D (i : Fin p.rows.size) := p.rows[i].1
def C (i : Fin p.rows.size) := p.rows[i].2

theorem cover (i : Fin p.rows.size) : i ∈ p.order := by rw [p.all]; exact covered i

theorem names (x : Fin p.n) : x ∈ p.coordinates := by rw [p.full]; exact covered x

@[simp] theorem order_length : p.order.length = p.rows.size := by rw [p.all,indices_length]
@[simp] theorem name_count : p.coordinates.length = p.n := by rw [p.full,indices_length]

def ofList (n : Nat) (rows : List (Pair rank n)) : Instance rank :=
  let a := rows.toArray
  ⟨n,indices n,a,indices a.size,rfl,rfl⟩

def cost (n k : Nat) := 3*n + 8*k + 6

/-- Materialize both index lists, allocate the row array, read its size
    and assemble the package. -/
def pack (n : Nat) (rows : List (Pair rank n)) :
    DAG.Run (ofList n rows) (cost n rows.length) :=
  let c := Meter.range n
  let a := Meter.array rows
  let o := Meter.range a.result.size
  ⟨⟨n,c.result,a.result,o.result,c.correct,o.correct⟩,
    c.ticks + a.ticks + o.ticks + 2,
    by
      dsimp [ofList]
      congr 1
      · exact c.correct
      · exact o.correct,
    by
      have hc := c.bound
      have ha := a.bound
      have ho := o.bound
      have eq : a.result.size = rows.length := by rw [a.correct,List.size_toArray]
      unfold cost
      omega⟩

end Instance
end JCA.LowerRun
