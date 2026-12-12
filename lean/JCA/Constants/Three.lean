import JCA.Constants.ReductionBits

namespace JCA.Constants.Verifier
open DAG

abbrev GraphData := Σ n, Edges (Fin n)

def graphCodec : Codec GraphData := Codec.sigma Codec.nat DAG.equations

def decode (G : GraphData) : Colouring.Graph G.1 G.2.length :=
  ⟨fun i => (G.2.get i).1,fun i => (G.2.get i).2⟩

theorem graph_width (G : GraphData) : G.1 + G.2.length ≤ (graphCodec.pack G).length := by
  change _ ≤ (Codec.nat.pack G.1 ++ (DAG.equations G.1).pack G.2).length
  rw [List.length_append,Codec.nat_size]
  have := (equations_bounds G.2).1
  omega

def Three (s : Bits) := ∃ G, s = graphCodec.pack G ∧ (decode G).Colourable

variable {q : Nat} {rank : Fin q → Nat} (only : ∀ s, rank s = 0) (K : Pair rank)

/-- Turn a vertex count and an edge list into an all-existential query.
    A malformed graph maps to an empty stream, which is not a query. -/
def reduce (s : Bits) : Bits :=
  match graphCodec.exactly s with
  | none => []
  | some G => graphBits only K (decode G) 3 (fun _ => False)

theorem reduced (G : GraphData) :
    reduce only K (graphCodec.pack G) = graphBits only K (decode G) 3 (fun _ => False) := by
  rw [reduce,(graphCodec.exactly_iff _ G).mpr rfl]

theorem reduction (s : Bits) : Three s ↔ Language rank (reduce only K s) := by
  constructor
  · rintro ⟨G,rfl,h⟩
    rw [reduced,three_iff]
    exact h
  · unfold reduce
    split
    · rintro ⟨I,bad,_⟩
      have h := congrArg List.length bad
      obtain ⟨n,m,t,u,F⟩ := I
      change 0 = (Codec.nat.pack n ++ _).length at h
      rw [List.length_append,Codec.nat_size] at h
      omega
    · rename_i G e
      exact fun yes => ⟨G,(graphCodec.exactly_iff ..).mp e,(three_iff ..).mp yes⟩

theorem reduction_size (s : Bits) : (reduce only K s).length ≤ 9*(q+3+s.length+1)^2 := by
  unfold reduce
  split
  · exact Nat.zero_le _
  · rename_i G e
    have le := graph_width G
    rw [(graphCodec.exactly_iff ..).mp e]
    exact Nat.le_trans (graph_degree only K (decode G) 3 _)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

theorem checked_reduction (s : Bits) :
    Three s ↔ ∃ w : Bits, w.length ≤ bits q (reduce only K s).length ∧
      (execute only (reduce only K s) w).1 :=
  (reduction only K s).trans (polynomial_verifier only K.alphabet _).2

end JCA.Constants.Verifier
