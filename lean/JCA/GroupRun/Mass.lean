import JCA.GroupRun.Packet

namespace JCA.GroupRun
open Groups
variable {S X Y : Type} {rank : S → Nat} {n : Nat}

def mass (es : Constraint rank X) := es.length + Colouring.written es

def fee (e : Eqn rank X) := 1 + Colouring.size e.lhs + Colouring.size e.rhs

theorem mass_cons (e : Eqn rank X) (es : Constraint rank X) :
    mass (e::es) = fee e + mass es := by
  simp only [mass,fee,Colouring.written,List.length_cons,List.map_cons,List.sum_cons]
  omega

theorem mass_append (es fs : Constraint rank X) :
    mass (es ++ fs) = mass es + mass fs := by
  induction es with
  | nil => simp [mass,Colouring.written]
  | cons e es ih => rw [List.cons_append,mass_cons,mass_cons,ih,Nat.add_assoc]

private theorem size_var (p : Pattern rank (Wire n)) :
    Colouring.size (p.sub var) = Colouring.size p := by
  induction p with
  | hole i => rfl
  | node f args ih =>
    simp only [Pattern.sub,Colouring.size]
    exact congrArg (fun u => (List.ofFn u).sum + 1) (funext ih)

theorem lift_mass (es : Clause rank n) : mass (lift es) = mass es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show lift (e::es) = number e :: lift es from rfl,mass_cons,mass_cons,ih]
    simp only [fee,number,Eqn.map,size_var]

theorem map_bound (xs : List X) (f : X → Eqn rank Y) (d : Nat)
    (h : ∀ i, fee (f i) ≤ d) : mass (xs.map f) ≤ xs.length * d := by
  induction xs with
  | nil => simp [mass,Colouring.written]
  | cons i xs ih =>
    rw [List.map_cons,mass_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h i)

theorem flat_bound (xs : List X) (f : X → Constraint rank Y) (d : Nat)
    (h : ∀ i, mass (f i) ≤ d) : mass (xs.flatMap f) ≤ xs.length * d := by
  induction xs with
  | nil => simp [mass,Colouring.written]
  | cons i xs ih =>
    rw [List.flatMap_cons,mass_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h i)

theorem port_bound (f : Ports n (Eqn rank X)) (d : Nat) (h : ∀ i j, fee (f i j) ≤ d) :
    mass (ports f) ≤ n * (stride n * d) := by
  unfold ports
  apply Nat.le_trans (flat_bound _ _ (stride n * d) ?_)
  · rw [LowerRun.indices_length]; exact Nat.le_refl _
  · intro i
    apply Nat.le_trans (map_bound _ _ _ (h i))
    rw [LowerRun.indices_length]
    exact Nat.mul_le_mul_right d (width_bound i)

theorem packet_mass (p : Packet rank) (alphabet : List S) :
    p.size alphabet = alphabet.length + 2*count p.n + 3 + mass p.meet + mass p.pins +
      mass p.grouped + mass p.agree + mass p.sample := by
  simp only [Packet.size,Direct.size,Packet.order,Monadic.input,Monadic.count,
    Packet.D,Packet.C,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,mass,
    show Colouring.written ([] : Constraint rank (Fin (count p.n))) = 0 from rfl]
  omega

end JCA.GroupRun
