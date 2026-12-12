import JCA.PureRun.Heights
import JCA.PureRun.Vector

namespace JCA.PureRun.Shared
open GroundPin renaming Alphabet → Kit
open Pattern
variable {S : Type} {rank : S → Nat} (A : Kit rank) {k : Nat}

def link (i : Fin (k+1)) (j : Fin (rank A.g)) : Fin (k+1) :=
  if j = A.first then ⟨i.val-1,by omega⟩ else 0

def gate (i : Fin (k+1)) : DAG.Gate rank (Fin 0) (Fin (k+1)) :=
  if i.val = 0 then .node A.a (fun j => Fin.elim0 (Fin.cast A.zero j))
  else .node A.g (link A i)

def table (k : Nat) : DAG.Table rank 0 (k+1) := DAG.tableOf (gate A)

def term (i : Fin (k+1)) : Pattern rank (Fin 0) := lift (A.spine i.val)

theorem denotes (k : Nat) : (DAG.graph (table A k)).Denotes (term A) := by
  intro i
  rw [table,DAG.read_tableOf]
  cases i using Fin.cases with
  | zero =>
    rw [gate,Fin.val_zero,if_pos rfl,DAG.Gate.term]
    change lift A.base = _
    rw [GroundPin.Alphabet.base,lift]
    congr 1
    funext j
    exact Fin.elim0 (Fin.cast A.zero j)
  | succ i =>
    rw [gate,Fin.val_succ,if_neg (Nat.succ_ne_zero _),DAG.Gate.term]
    change lift (A.wrap (A.spine i.val)) = _
    rw [GroundPin.Alphabet.wrap,lift]
    congr 1
    funext j
    rw [link]
    split <;> rfl

theorem decreasing (i j : Fin (k+1))
    (mem : j ∈ ((DAG.graph (table A k)).read i).children) : j.val < i.val := by
  rw [table,DAG.read_tableOf,gate] at mem
  split at mem
  · obtain ⟨x,_⟩ := DAG.Gate.children_node.mp mem
    exact Fin.elim0 (Fin.cast A.zero x)
  · obtain ⟨x,rfl⟩ := DAG.Gate.children_node.mp mem
    rw [link]
    split <;> simp only [Fin.val_zero] <;> omega

/-- The natural numbers in the packet are sample root pointers.
    Both constructor labels and every child pointer are materialized. -/
structure Document (rank : S → Nat) where
  packet : Packet
  last : Nat
  nodes : DAG.Table rank 0 (last+1)

def encode (p : Packet) : Document rank := ⟨p,peak p.labels,table A (peak p.labels)⟩

namespace Document
variable (d : Document rank)

/-- A denotation of the table gives every sample coordinate the
    value of its indicated root. -/
def Describes (v : Fin d.packet.width → Tree rank) :=
  ∃ t, (DAG.graph d.nodes).Denotes t ∧ ∀ x, ∃ i, i.val = d.packet.height x ∧ t i = lift (v x)

def Yes := ∃ v, d.Describes v ∧ LinearExamples.Plain (d.packet.D rank) (d.packet.C rank)
  [fun x => (lift (v x) : Pattern rank Empty)]

include A in
theorem unique {u v} (a : d.Describes u) (b : d.Describes v) : u = v := by
  obtain ⟨t,ta,ha⟩ := a
  obtain ⟨s,tb,hb⟩ := b
  obtain rfl := ta.unique A.signature tb
  funext x
  obtain ⟨i,ei,hi⟩ := ha x
  obtain ⟨j,ej,hj⟩ := hb x
  obtain rfl := Fin.ext (ei.trans ej.symm)
  have eq := congrArg (fun p => Pattern.eval (fun _ => A.base) p) (hi.symm.trans hj)
  simpa only [eval_lift] using eq

end Document

variable (p : Packet)

theorem describes : (encode A p).Describes (A.spine ∘ p.height) := by
  refine ⟨term A,denotes A _,fun x => ?_⟩
  have le := le_peak (p.labels.get_mem x)
  exact ⟨⟨p.height x,Nat.lt_succ_of_le le⟩,rfl,rfl⟩

theorem correct : (encode A p).Yes ↔ p.Yes A := by
  constructor
  · rintro ⟨v,desc,yes⟩
    obtain rfl := Document.unique A _ desc (describes A p)
    exact yes
  · exact fun yes => ⟨_,describes A p,yes⟩

end JCA.PureRun.Shared
