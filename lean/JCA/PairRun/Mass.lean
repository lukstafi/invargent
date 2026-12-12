import JCA.PairRun.Head
import JCA.GroupRun.Mass
import JCA.OffsetRun.Lengths

namespace JCA.PairRun
open PairWords
open Words (Signature Letter Gate)
open Groups (Port ports width)
open GroupRun (mass fee mass_cons mass_append port_bound flat_bound stride width_bound)
variable {S A : Type} {rank : S → Nat} {n m k : Nat}

theorem size_var (p : Pattern rank (Wire n)) : Colouring.size (p.sub var) = Colouring.size p := by
  induction p with
  | hole => rfl
  | node s args ih =>
    simp only [Pattern.sub,Colouring.size]
    exact congrArg (fun w => (List.ofFn w).sum + 1) (funext ih)

theorem mass_indexed (es : Clause rank n) : mass (indexed es) = mass es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show indexed (e::es) = number e :: indexed es from rfl,mass_cons,mass_cons,ih]
    simp only [fee,number,Eqn.map,size_var]

theorem packet_mass (p : Packet rank) (alphabet : List S) :
    p.size alphabet = alphabet.length + 2*count p.n + 2 +
      mass p.meet + mass p.pins + mass p.sample := by
  simp only [Packet.size,Direct.size,Packet.order,Monadic.input,Monadic.count,
    Packet.D,Packet.C,List.length_cons,List.length_nil,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil,mass,
    show Colouring.written ([] : Page rank p.n) = 0 from rfl]
  omega

variable (s : Signature rank) (b : Letter rank) (f : A → Nat)
    (gs : Fin k → Gate A (Fin m))

theorem meet_mass (n : Nat) : mass (meet rank n) ≤ n*(stride n*3) :=
  port_bound _ _ (fun _ _ => Nat.le_refl _)

theorem low_nodes (i : Fin n) : (low s b i).nodes = i.val+3 := by
  simp [low,Groups.label,Tandem.Growth.nodes,Words.base_size]
  omega

theorem fixed_nodes (i : Fin n) (t : Nat) : (fixed s b i t).nodes = i.val+t+7 := by
  simp [fixed,tailWord,Tandem.Growth.next_nodes,Tandem.Growth.nodes,Words.base_size]
  omega

theorem special_nodes (t : Nat) : (special s b t).nodes = t+7 := by
  simp [special,tailWord,Tandem.Growth.next_nodes,Tandem.Growth.nodes,Words.base_size]
  omega

theorem pins_mass (n : Nat) : mass (pins s b n) ≤ n*(stride n*(n+4)) := by
  apply port_bound
  intro i j
  simp [fee,Colouring.size,low_nodes]
  omega

theorem marker_fee (i : Group m k) (j : Port i) :
    fee (marker s b gs i j) ≤ stride (extent m k)+extent m k+9 := by
  have w := width_bound i
  have sp := span_le gs i j.val
  have small : max (extent m k) j.val ≤ stride (extent m k) := by
    have := Groups.wide i
    omega
  simp only [fee,marker,Colouring.size]
  cases e : desc gs i j.val with
  | none => simp [fields,Words.step_size,Colouring.size]
  | some a =>
    rw [e] at sp
    cases a <;> simp [span,value,low_nodes,fixed_nodes,special_nodes] at sp ⊢ <;> omega

theorem marker_mass :
    let n := extent m k
    mass (ports (marker s b gs)) ≤ n*(stride n*(stride n+n+9)) :=
  port_bound _ _ (marker_fee s b gs)

variable (d : Nat) (le : ∀ a, f a ≤ d)
include le

theorem comparison_fee (j : Fin k) (g : Gate A (Fin m)) :
    fee (PairWords.compare s b f j g) ≤ d+k+8 := by
  cases g <;>
    simp [fee,PairWords.compare,Colouring.size,special_nodes,OffsetRun.spell_size,Code.letter_length] <;>
    try omega
  rename_i a _ _
  have := le a
  omega

theorem row_mass (j : Fin k) : mass (row s b f gs j) ≤ d+k+23 := by
  have h := comparison_fee s b f d le j (gs j)
  simp only [row,mass_cons,link]
  change 3+(3+(3+(3+(3+(fee (PairWords.compare s b f j (gs j))+0))))) ≤ _
  omega

theorem sample_mass :
    let n := extent m k
    mass (sample s b f gs) ≤ n*(stride n*(stride n+n+9)) + k*(d+k+23) := by
  rw [sample,mass_append]
  apply Nat.add_le_add (marker_mass s b gs)
  apply Nat.le_trans (flat_bound _ _ _ (row_mass s b f gs d le))
  rw [LowerRun.indices_length]
  exact Nat.le_refl _

end JCA.PairRun
