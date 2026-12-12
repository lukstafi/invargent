import JCA.Tandem.Reduction

namespace JCA.Tandem
open Words Colouring LowerRun
variable {S : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (alphabet : List S)

def mass (e : Constraint rank (Place k)) := e.length + Colouring.written e

theorem demand_size (k) : mass (demand rank k) = 3*k := by
  simp [mass,demand,Colouring.written,Colouring.size,List.map_map,Function.comp_def,
    Colouring.sum_of_map _ _ 2 (fun _ => rfl)]
  omega

theorem result_size (k) : mass (result s k) = 3*k := by
  simp [mass,result,Colouring.written,Colouring.size,List.map_map,Function.comp_def,
    base_size,Colouring.sum_of_map _ _ 2 (fun _ => rfl)]
  omega

theorem packet_size (e : Constraint rank (Place k)) :
    (packet s e).size alphabet = alphabet.length + 2 + 12*k + mass e := by
  have hd := demand_size (rank := rank) k
  have hc := result_size s k
  simp only [Packet.size,packet,Packet.pre,Packet.post,Direct.size,Monadic.input,Monadic.count,
    List.map_cons,List.sum_cons,List.map_nil,List.length_cons,List.sum_nil,List.length_nil,
    show Colouring.written ([] : Constraint rank (Place k)) = 0 from rfl,mass] at hd hc ⊢
  omega

theorem draw_size (j : Fin k) (g : Gate (Letter rank) (Fin m)) :
    mass (draw s j g) ≤ 9 := by
  cases g <;> simp [mass,draw,datum,Colouring.written,Colouring.size,step_size,base_size]

theorem row_size (gs : Tests rank m k) :
    mass (row s gs) ≤ 9*k := by
  suffices ∀ js : List (Fin k),
      mass (js.flatMap (fun j => draw s j (gs j))) ≤ 9*js.length by
    simpa [row] using this (LowerRun.indices k)
  intro js
  induction js with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    have sums (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
      induction a <;> simp_all [Nat.add_assoc]
    have step := draw_size s j (gs j)
    simp only [mass,Colouring.written,List.flatMap_cons,List.length_cons,
      List.length_append,List.map_append,sums] at ih step ⊢
    omega

theorem build_size (ls : List (Gate (Letter rank) (Fin m))) :
    (build s ls).size alphabet ≤ alphabet.length + 2 + 12*m + 21*ls.length := by
  rw [build,packet_size]
  have := row_size s ls.get
  omega

theorem compile_size (es : System (Letter rank) (Fin m)) :
    (compile s es).size alphabet ≤ alphabet.length + 14 + 99*Direct.cells es := by
  apply Nat.le_trans (build_size ..)
  simp only [program,List.length_map,Normalize.gate_count,Direct.cells]
  omega

end JCA.Tandem
