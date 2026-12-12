import JCA.GroupRun.Measured

namespace JCA.GroupRun
open Groups
open Words (Gate Signature Letter System)
open Words.Normalize (emit symbols gate_count)
variable {S : Type} {rank : S → Nat} {n m k : Nat} (s : Signature rank) (b : Letter rank)

def portCount (n : Nat) := ((LowerRun.indices n).map fun i => width i + 1).sum

theorem port_count (n : Nat) : 2 * portCount n = (n+2) * n * (n+1) := by
  suffices ∀ j h, 2 * ((LowerRun.descend n j h).map fun i => width i + 1).sum =
      (n+2) * j * (j+1) from this n _
  intro j
  induction j with
  | zero => intro; simp [LowerRun.descend]
  | succ j ih =>
    intro h
    rw [LowerRun.descend,List.map_cons,List.sum_cons,Nat.mul_add,ih]
    rw [Nat.mul_succ ((n+2)*(j+1)),Nat.mul_succ (n+2) j,
      Nat.add_mul ((n+2)*j),Nat.mul_succ (n+2) j]
    simp only [width]
    omega

theorem ports_length {X : Type} (f : Ports n X) : (ports f).length = portCount n := by
  simp [ports,List.length_flatMap,portCount]

theorem tags_length (n : Nat) : (tags s b n).length + n = portCount n := by
  suffices ∀ xs : List (Fin n), (xs.map width).sum + xs.length =
      (xs.map fun i => width i + 1).sum by
    simpa only [tags,List.length_flatMap,List.length_map,LowerRun.indices_length,portCount]
      using this (LowerRun.indices n)
  intro xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

def product : Gate (Letter rank) (Fin m) → Bool
  | .product .. => true
  | _ => false

def products (gs : Tandem.Tests rank m k) := (LowerRun.indices k).countP (product ∘ gs)

theorem sample_length (gs : Tandem.Tests rank m k) :
    (sample s gs).length = m + 2*products gs := by
  rw [sample,List.length_append,List.length_map,LowerRun.indices_length]
  congr 1
  unfold products
  generalize LowerRun.indices k = xs
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.countP_cons,Function.comp_apply]
    cases gs j <;> simp [link,product] <;> omega

def Packet.equations (p : Packet rank) := Monadic.count Packet.order p.D p.C

/-- Each port contributes five equations on average. Two links per
    product gate account for the rest. -/
theorem equations_build (ls : List (Gate (Letter rank) (Fin m))) :
    (convert (Groups.build s b ls)).equations =
      5*portCount (m + ls.length) + 2*products ls.get := by
  have := tags_length s b (m+ls.length)
  simp only [Packet.equations,Monadic.count,Packet.order,Packet.D,Packet.C,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,convert,Groups.build,pre,post,
    lift,List.length_map,List.length_append,List.length_nil,meet,pins,grouped,agree,
    ports_length,low,LowerRun.indices_length,sample_length]
  omega

theorem group_count (es : System (Letter rank) (Fin m)) :
    (run s b es).result.n = m + 2*(symbols es + 3*es.length) + 1 := by
  rw [(run s b es).correct]
  simp only [compile,Groups.compile,convert,Groups.build,Tandem.program,List.length_map,gate_count]
  omega

theorem equation_count (es : System (Letter rank) (Fin m)) :
    let p := (run s b es).result
    p.equations = 5*portCount p.n + 2*products (Tandem.program m (emit 0 es)).get := by
  rw [(run s b es).correct]
  exact equations_build ..

end JCA.GroupRun
