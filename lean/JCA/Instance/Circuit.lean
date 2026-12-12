import JCA.Instance.Size

namespace JCA.Binary.Graph

/-- Pointers to two other gates replace the children in a fork. -/
inductive Gate (V : Type) (m : Nat) where
  | atom
  | hole (v : V)
  | fork (l r : Fin m)

variable {V : Type} {m : Nat}

def Gate.eval (values : Fin m → Bin V) : Gate V m → Bin V
  | .atom => .a
  | .hole v => .hole v
  | .fork l r => .fork (values l) (values r)

def Gate.uses (j : Fin m) : Gate V m → Prop
  | .fork l r => j = l ∨ j = r
  | _ => False

/-- The graph data consist of the gates and an ordered list of outputs.
    A decreasing rank on the wires certifies acyclicity. -/
structure Circuit (V : Type) (m : Nat) where
  gate : Fin m → Gate V m
  outputs : List (Fin m)
  acyclic : ∃ rank : Fin m → Nat, ∀ i j, (gate i).uses j → rank j < rank i

namespace Circuit

def Evaluates (c : Circuit V m) (values : Fin m → Bin V) :=
  ∀ i, (c.gate i).eval values = values i

def Renders (c : Circuit V m) (ts : List (Bin V)) :=
  ∃ values, c.Evaluates values ∧ c.outputs.map values = ts

theorem deterministic {c : Circuit V m} {f g : Fin m → Bin V}
    (a : c.Evaluates f) (b : c.Evaluates g) : f = g := by
  obtain ⟨rank,lt⟩ := c.acyclic
  have eq (d : Nat) (i : Fin m) (small : rank i < d) : f i = g i := by
    induction d generalizing i with
    | zero => omega
    | succ d ih =>
      rw [← a i, ← b i]
      cases e : c.gate i with
      | atom | hole => rfl
      | fork l r =>
        have lsmall := lt i l (by rw [e]; exact .inl rfl)
        have rsmall := lt i r (by rw [e]; exact .inr rfl)
        rw [Gate.eval, Gate.eval, ih l (by omega), ih r (by omega)]
  exact funext fun i => eq (rank i + 1) i (by omega)

theorem unique {c : Circuit V m} {ts us : List (Bin V)}
    (a : c.Renders ts) (b : c.Renders us) : ts = us := by
  obtain ⟨f,h,rfl⟩ := a
  obtain ⟨g,k,rfl⟩ := b
  rw [deterministic h k]

theorem length {c : Circuit V m} {ts : List (Bin V)}
    (h : c.Renders ts) : c.outputs.length = ts.length := by
  obtain ⟨f,_,rfl⟩ := h
  exact (List.length_map _).symm

end Circuit

variable {xs ts : List (Bin V)}

/-- A graph for single-letter roots may contain unused nodes. Keep
    the nodes over the one-constant alphabet. They still form a graph. -/
private theorem trim (h : Contains xs ts) (single : ∀ t ∈ ts, One t) :
    ∃ ys, Contains ys ts ∧ (∀ y ∈ ys, One y) ∧ ys.length ≤ xs.length := by
  classical
  let ys := xs.filter (fun x => decide (One x))
  have mem (t : Bin V) : t ∈ ys ↔ t ∈ xs ∧ One t := by simp [ys]
  refine ⟨ys, ⟨?_,fun t ht => (mem _).mpr ⟨h.2 _ ht,single _ ht⟩⟩,
    fun y hy => ((mem _).mp hy).2, List.length_filter_le _ _⟩
  intro l r fork
  obtain ⟨both,ok⟩ := (mem _).mp fork
  have children := h.1 l r both
  simp only [List.not_mem_nil,false_or] at children
  exact ⟨.inr ((mem _).mpr ⟨children.1,ok.1⟩),.inr ((mem _).mpr ⟨children.2,ok.2⟩)⟩

private theorem gate_for (closed : Supported [] xs) (single : ∀ t ∈ xs, One t)
    (i : Fin xs.length) :
    ∃ gate : Gate V xs.length, gate.eval xs.get = xs.get i ∧
      ∀ j, gate.uses j → nodes (xs.get j) < nodes (xs.get i) := by
  have mem := xs.get_mem i
  cases e : xs.get i with
  | a => exact ⟨.atom,rfl,fun _ h => h.elim⟩
  | b => rw [e] at mem; exact (single _ mem).elim
  | hole x => exact ⟨.hole x,rfl,fun _ h => h.elim⟩
  | fork l r =>
    rw [e] at mem
    have h := closed l r mem
    simp only [List.not_mem_nil,false_or] at h
    obtain ⟨left,hl⟩ := List.get_of_mem h.1
    obtain ⟨right,hr⟩ := List.get_of_mem h.2
    refine ⟨.fork left right,by rw [Gate.eval,hl,hr],?_⟩
    intro j hj
    rcases hj with l_eq | r_eq
    · rw [l_eq,hl,nodes]; omega
    · rw [r_eq,hr,nodes]; omega

private theorem addresses (h : ∀ t ∈ ts, t ∈ xs) :
    ∃ output : List (Fin xs.length), output.map xs.get = ts := by
  induction ts with
  | nil => exact ⟨[],rfl⟩
  | cons t ts ih =>
    obtain ⟨i,hi⟩ := List.get_of_mem (h t (.head ts))
    obtain ⟨is,hs⟩ := ih (fun x hx => h x (.tail _ hx))
    exact ⟨i::is,by rw [List.map_cons,hi,hs]⟩

theorem Contains.circuit (h : Contains xs ts) (single : ∀ t ∈ ts, One t) :
    ∃ m ≤ xs.length, ∃ c : Circuit V m, c.Renders ts := by
  obtain ⟨ys,closed,one,le⟩ := trim h single
  obtain ⟨out,eq⟩ := addresses closed.2
  have select := gate_for closed.1 one
  let c : Circuit V ys.length := {
    gate := fun i => (select i).choose
    outputs := out
    acyclic := ⟨fun i => nodes (ys.get i), fun i => (select i).choose_spec.2⟩ }
  exact ⟨ys.length,le,c,ys.get,fun i => (select i).choose_spec.1,eq⟩

end JCA.Binary.Graph

namespace JCA.Binary.Problem.Index.Input
open Graph

variable {G I H : Type} {L : Layout (G ⊕ I)} {R : Problem L H} {E : R.Index} {n : Nat}
    [DecidableEq I]

theorem circuit (B : E.Input n) : ∃ m ≤ graphBound n, ∃ c : Circuit R.Var m,
    c.outputs.length = 8 ∧ c.Renders (roots E.reduce) := by
  obtain ⟨xs,h,le⟩ := B.polynomial
  have one (t) (ht : t ∈ roots E.reduce) : One t := by
    obtain ⟨b,_,q⟩ := List.mem_flatMap.mp ht
    obtain ⟨e,mem,sides⟩ := List.mem_flatMap.mp q
    have both : One e.1 ∧ One e.2 := by
      rcases List.mem_append.mp mem with pre | post
      · exact (E.reduce_single b).1 _ pre
      · exact (E.reduce_single b).2 _ post
    simp only [List.mem_cons,List.not_mem_nil,or_false] at sides
    rcases sides with rfl | rfl
    · exact both.1
    · exact both.2
  obtain ⟨m,bound,c,ok⟩ := h.circuit one
  exact ⟨m,Nat.le_trans bound le,c,(Circuit.length ok).trans (root_count E),ok⟩

end JCA.Binary.Problem.Index.Input
