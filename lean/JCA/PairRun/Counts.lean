import JCA.PairRun.Work
import JCA.GroupRun.Counts

namespace JCA.PairRun
open PairWords
open Words (Signature Letter Gate System)
open Words.Normalize (emit symbols gate_count)
open GroupRun (portCount ports_length)
variable {S A : Type} {rank : S → Nat} {m k : Nat}
    (s : Signature rank) (b : Letter rank) (f : A → Nat)

def Packet.equations (p : Packet rank) := Monadic.count Packet.order p.D p.C

theorem sample_length (gs : Fin k → Gate A (Fin m)) :
    (sample s b f gs).length = portCount (extent m k) + 6*k := by
  rw [sample,List.length_append,ports_length]
  congr 1
  suffices ∀ xs : List (Fin k), (xs.flatMap (row s b f gs)).length = 6*xs.length by
    simpa only [LowerRun.indices_length] using this (LowerRun.indices k)
  intro xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,
      show (row s b f gs j).length = 6 from rfl,Nat.mul_succ,Nat.add_comm]

theorem build_count (ls : List (Gate A (Fin m))) :
    (build s b f ls).equations = 3*portCount (extent m ls.length) + 6*ls.length := by
  simp only [Packet.equations,Monadic.count,Packet.order,Packet.D,Packet.C,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,build,indexed,
    List.length_map,List.length_nil,meet,pins,ports_length,sample_length]
  omega

/-- Each port has three equations, and each normalized gate has six. -/
theorem equation_count (es : System A (Fin m)) :
    let p := compile s b f es
    p.equations = 3*portCount p.n + 6*(symbols es + 3*es.length) := by
  intro p
  unfold p compile
  rw [build_count]
  simp only [build,Offsets.program,List.length_map,gate_count]

theorem groups_bounds (es : System A (Fin m)) :
    Direct.cells es + 1 ≤ (compile s b f es).n ∧ (compile s b f es).n ≤ groups (Direct.cells es) := by
  rw [group_count]
  unfold Direct.cells groups
  omega

end JCA.PairRun
