import JCA.SampleDAG.Catalog

namespace JCA.SampleDAG
open Pattern Certificate LinearExamples

variable {S X : Type} {rank : S → Nat} {n : Nat} [DecidableEq S] [DecidableEq X]
attribute [local instance] Decision.termEq

/-- The first position containing a blank names that blank throughout
    its own tuple. Both child pointers and blank names fit in the table. -/
private def encodeGate (ts : List (Pattern rank X)) (cl : Closed ts) :
    (p : Pattern rank X) → p ∈ ts → DAG.Gate rank (Fin ts.length) (Fin ts.length)
  | .hole x, h => .input (DAG.number ts (.hole x) h)
  | .node f a, h => .node f (fun i => DAG.number ts (a i) (cl h i))

def encode (e : Fin n → Pattern rank X) : Sample rank n :=
  let ts := catalog e
  ⟨ts.length,
    DAG.tableOf (fun i => encodeGate ts (catalog_closed e) (ts.get i) (ts.get_mem i)),
    Vector.ofFn (fun i => DAG.number ts (e i) (catalog_root e i))⟩

def ownName {k : Nat} (i : Fin k) : DAG.Gate rank (Fin k) (Fin k) → Bool
  | .input j => decide (j = i)
  | .node .. => true

private theorem ownName_gate (ts : List (Pattern rank X)) (cl : Closed ts)
    (p : Pattern rank X) (h : p ∈ ts) (i : Fin ts.length) :
    ownName i (encodeGate ts cl p h) ↔
      ∀ x (mem : hole x ∈ ts), p = hole x → DAG.number ts (.hole x) mem = i := by
  cases p with
  | hole x =>
    rw [encodeGate,ownName,decide_eq_true_eq]
    constructor
    · rintro eq _ _ e
      cases e
      exact eq
    · exact fun test => test x h rfl
  | node => simp [encodeGate,ownName]

/-- Every occurrence gets its own cell. A blank points to the first
    cell carrying the same name. -/
theorem ownName_encode (e : Fin n → Pattern rank X) (i : Fin (catalog e).length) :
    ownName i ((DAG.graph (encode e).data.nodes).read i) ↔
      ∀ x (mem : hole x ∈ catalog e), (catalog e).get i = hole x →
        DAG.number (catalog e) (.hole x) mem = i := by
  simp only [encode,DAG.read_tableOf,ownName_gate]

theorem encode_size (e : Fin n → Pattern rank X) :
    (encode e).size = weight (names n) e := catalog_length e

/-- Only used to prove representation. A blank outside the table
    cannot occur in the example and may be sent to any ground tree. -/
private def localName (base : Tree rank) (ts : List (Pattern rank X)) (x : X) :
    Term rank ts.length :=
  if h : hole x ∈ ts then hole (DAG.number ts (.hole x) h) else lift base

private theorem term_gate (base : Tree rank) (ts : List (Pattern rank X)) (cl : Closed ts)
    (p : Pattern rank X) (h : p ∈ ts) :
    (encodeGate ts cl p h).term (fun i => (ts.get i).sub (localName base ts)) =
      p.sub (localName base ts) := by
  cases p with
  | hole x => simp only [encodeGate,DAG.Gate.term,sub,localName,dif_pos h]
  | node f args =>
    rw [encodeGate,DAG.Gate.term,sub]
    exact congrArg (node f) (by funext i; rw [DAG.get_number])

theorem represents_encode (base : Tree rank) (e : Fin n → Pattern rank X) :
    (encode e).Represents e := by
  let ts := catalog e
  let f := localName base ts
  refine ⟨fun i => (e i).sub f,⟨fun j => (ts.get j).sub f,?_,?_⟩,?_⟩
  · intro i
    simp only [encode,DAG.read_tableOf]
    exact (term_gate base ts (catalog_closed e) (ts.get i) (ts.get_mem i)).symm
  · intro i
    simp only [encode,ts,DAG.get_ofFn,DAG.get_number]
  · funext v
    apply propext
    constructor
    · rintro ⟨σ,h⟩
      exact ⟨fun x => (f x).eval σ,fun i => (h i).trans (eval_sub _ _ _)⟩
    · rintro ⟨ρ,h⟩
      let fill (j : Fin ts.length) := match ts.get j with
        | .hole x => ρ x
        | .node .. => base
      refine ⟨fill,fun i => ?_⟩
      rw [eval_sub,h i]
      apply congr_eval
      intro x occ
      have mem : hole x ∈ ts := catalog_hole e i occ
      simp only [f,localName,dif_pos mem,eval,fill,DAG.get_number]

end JCA.SampleDAG
