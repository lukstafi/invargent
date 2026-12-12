import JCA.OffsetRun.Exact

namespace JCA.OffsetRun
open Offsets
open Words (Signature Gate base_size step_size)
open GroupRun (mass mass_append mass_cons fee)
variable {S A X : Type} {rank : S → Nat} {m k : Nat}

/-- Each check costs three cells for the equation and its two ends.
    Letter gates add a step, and products add two three-cell ties. -/
def extra : Gate A X → Nat
  | .letter .. => 1
  | .product .. => 6
  | _ => 0

def extras (gs : List (Gate A X)) := (gs.map extra).sum

theorem reverse_labelSum (xs : List X) (f : X → Nat) :
    ((LowerRun.indices xs.length).map fun i => f (xs.get i)).sum = (xs.map f).sum := by
  suffices ∀ k h, ((LowerRun.descend xs.length k h).map fun i => f (xs.get i)).sum =
      ((xs.take k).map f).sum by simpa using this xs.length (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro; rfl
  | succ k ih =>
    intro h
    rw [LowerRun.descend,List.map_cons,List.sum_cons,ih,List.take_succ_eq_append_getElem h,
      List.map_append,join_sum,Nat.add_comm]
    simp

variable (s : Signature rank)

theorem gate_labelSum (gs : Fin k → Gate A (Fin m)) (is : List (Fin k)) :
    mass (is.map fun j => test s j (gs j)) + mass (is.flatMap fun j => link rank j (gs j)) =
      3*is.length + (is.map fun j => extra (gs j)).sum := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.map_cons,mass_cons,List.flatMap_cons,mass_append,List.length_cons,
      List.map_cons,List.sum_cons]
    have single : fee (test s i (gs i)) + mass (link rank i (gs i)) = 3 + extra (gs i) := by
      cases gs i <;> simp [test,link,data,extra,fee,mass,Colouring.written,Colouring.size,
        step_size,base_size]
    omega

theorem gates_exact (ls : List (Gate A (Fin m))) :
    mass (checks s ls.get) + mass (sample s ls.get) = 3*(m+ls.length) + extras ls := by
  have sum := gate_labelSum s ls.get (LowerRun.indices ls.length)
  rw [LowerRun.indices_length,reverse_labelSum] at sum
  rw [sample,mass_append,map_fee]
  have pins : ((LowerRun.indices m).map fun i =>
      fee (⟨.hole (.h (Fin.castAdd ls.length i)),Pattern.lift s.base⟩ :
        Eqn rank (Wire (m+ls.length)))).sum = 3*m := by
    simp only [fee,Colouring.size,Colouring.size_lift,base_size]
    have h (xs : List (Fin m)) : (xs.map fun _ => 3).sum = 3*xs.length := by
      induction xs <;> simp [*] <;> omega
    simpa only [LowerRun.indices_length] using h (LowerRun.indices m)
  unfold checks extras
  omega

def fixedSize (n : Nat) := 2*width n + 2 + 12*span n + 2*tagSum (span n) + 3*n

def labelSum (w : Labels k) := (grid w).sum

def footprint (w : Labels k) := 2*width k + 2 + 12*span k + 2*labelSum w + 3*k

theorem build_exactBy (ls : List (Gate A (Fin m))) (w : Labels (m+ls.length)) (alphabet : List S) :
    (convert (buildBy s ls w)).size alphabet = alphabet.length + footprint w + extras ls := by
  have u : mass (upBy s w) = 3*span (m+ls.length) + labelSum w := by
    apply grid_fee
    intro i j
    simp only [fee,spell_size,power,List.length_replicate,Colouring.size]
    omega
  have d : mass (downBy s w) = 3*span (m+ls.length) + labelSum w := by
    apply grid_fee
    intro i j
    simp only [fee,spell_size,power,List.length_replicate,Colouring.size]
    omega
  rw [written]
  simp only [buildBy,convert,preBy,post,mass_indexed,mass_append,meet_eq,pins_eq,u,d,footprint]
  have := gates_exact s ls
  omega

theorem build_exact (ls : List (Gate A (Fin m))) (alphabet : List S) :
    (convert (build s ls)).size alphabet = alphabet.length + fixedSize (m+ls.length) + extras ls := by
  have eq := build_exactBy s ls tag alphabet
  simp only [footprint,labelSum,grid_sum] at eq
  exact eq

end JCA.OffsetRun
