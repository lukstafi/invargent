import JCA.Constants.Reduction
import JCA.Colouring.Size

namespace JCA.Constants
open Pattern Colouring

variable {S : Type} {rank : S → Nat} {n m : Nat}

theorem atom_nodes (a : S) (h : rank a = 0) : (atom a h).nodes = 1 := by
  rw [atom,Tree.nodes]
  have nil (f : Fin (rank a) → Nat) : List.ofFn f = [] :=
    List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn,h])
  rw [nil]; rfl

@[simp] theorem num_rows : (rows m).length = m+2 := by simp [rows]

theorem count_rows (f : Row m → Nat) (k) (edge : ∀ i, f (.edge i) = k) :
    ((rows m).map f).sum = f .vertices + f .colours + m * k := by
  rw [rows,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.map_map]
  rw [sum_of_map (indices m) (f ∘ Row.edge) _ edge,length_indices,Nat.add_assoc]

def equationsIn (f : Row m → Constraint rank (Names k n)) :=
  ((rows m).map (fun i => (f i).length)).sum

def symbolsIn (f : Row m → Constraint rank (Names k n)) :=
  ((rows m).map (fun i => written (f i))).sum

namespace Pair
variable (K : Pair rank) (G : Graph n m) (k : Nat)

theorem sizes :
    equationsIn (K.D G k) = n + k + 2*m ∧
    equationsIn (K.C (m := m) k n) = n ∧
    symbolsIn (K.D G k) = 2*(n + k + 2*m) ∧
    symbolsIn (K.C (m := m) k n) = 2*n := by
  have light : K.light.nodes = 1 := atom_nodes _ _
  have dark : K.dark.nodes = 1 := atom_nodes _ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [equationsIn,count_rows _ 2 (fun _ => rfl)]
    simp [D,Nat.mul_comm]
  · rw [equationsIn,count_rows _ 0 (fun _ => rfl)]
    simp [C]
  · rw [symbolsIn,count_rows _ 4]
    · simp [D,written,pin,Function.comp_def,size,light,dark,sum_of_map _ _ 2 (fun _ => rfl)]
      omega
    · intro i
      simp [D,written,pin,size,light,dark]
  · rw [symbolsIn,count_rows _ 0 (fun _ => rfl)]
    simp [C,written,pin,Function.comp_def,size,light,sum_of_map _ _ 2 (fun _ => rfl)]
    omega

/-- Count each quantified name, implication, equation, and term node.
    A name appearing in a term occupies one node. -/
def cost :=
  let d := K.D G k
  let c := K.C (m := m) k n
  k + n + (rows m).length + equationsIn d + equationsIn c + symbolsIn d + symbolsIn c

theorem cost_eq : K.cost G k = 4*k + 7*n + 7*m + 2 := by
  obtain ⟨a,b,c,d⟩ := K.sizes G k
  simp only [cost,a,b,c,d,num_rows]
  omega

end Pair
end JCA.Constants
