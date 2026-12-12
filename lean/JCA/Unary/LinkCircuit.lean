import JCA.Unary.LinkTest
import JCA.Unary.GuardCounts

namespace JCA.Unary.Links
open CNF
variable {A X B : Type}

def build (cs : Words.CNF B) (gs : Guarded.GuardList A X B) (es : System A X) :=
  Guarded.build cs [] es ++ gs.flatMap (test (width (Words.Normalize.symbols es)))

def cost (cs : Words.CNF B) (gs : Guarded.GuardList A X B) (es : System A X) :=
  Guarded.count cs.flatten.length cs.length (Words.Normalize.symbols es) (gs.length + es.length)

theorem build_size (cs : Words.CNF B) (gs : Guarded.GuardList A X B) (es : System A X) :
    (build cs gs es).length = cost cs gs es := by
  rw [build,List.length_append,Guarded.build_size,tests_size]
  simp only [Guarded.cost,Guarded.total,Words.guardSymbols,List.map_nil,List.sum_nil,
    List.length_nil,Nat.zero_add,cost,Guarded.count,clauseCount]
  rw [Nat.mul_add (2 * _)]
  omega

def solution (gs : Guarded.GuardList A X B) (es : System A X)
    (u : Guarded.Node A X B → Bool) : X → List A :=
  instantiate (Guarded.select (Guarded.flags u) gs es)
    (recover (width (Words.Normalize.symbols es)) (Guarded.values u))

theorem build_sound [Subsingleton A] {cs : Words.CNF B} {gs : Guarded.GuardList A X B}
    {es : System A X} {u} (simple : Simple gs) (h : Models u (build cs gs es)) :
    Words.Guarded (solution gs es u) (Guarded.flags u) cs gs es := by
  rw [build,combined,Guarded.built,Guarded.each u (test _) gs] at h
  obtain ⟨⟨bits,ok,_,plain⟩,links⟩ := h
  simp only [Guarded.total,Words.guardSymbols,List.map_nil,List.sum_nil,Nat.zero_add] at plain
  apply (Guarded.guarded_iff ..).mpr
  refine ⟨Guarded.clauses_sound ok,instantiate_solves ?_⟩
  unfold Balanced
  rw [Guarded.selected]
  refine ⟨fun g m eq => ?_,fun p m =>
    Guarded.testIf_sound bits (Nat.succ_pos _) (plain p m) (bits true)⟩
  have verified := (test_iff ..).mp (links g m) eq
  rw [read_sound (simple g m).1 bits,read_sound (simple g m).2 bits] at verified
  exact verified

theorem build_complete {cs : Words.CNF B} {gs : Guarded.GuardList A X B} {es : System A X}
    {σ v} (simple : Simple gs) (h : Words.Guarded σ v cs gs es) :
    Words.ThreeSAT.Sat (build cs gs es) := by
  obtain ⟨k,selected,lt⟩ := small simple h
  unfold Balanced at selected
  rw [Guarded.selected] at selected
  suffices Models (Guarded.extend v k) (build cs gs es) from ⟨_,this⟩
  rw [build,combined,Guarded.each _ (test _) gs]
  constructor
  · exact Guarded.build_complete h.1 (by
      simpa [Guarded.total,Words.guardSymbols] using lt) selected.2
  · have fit (x) : k x < 2 ^ width (Words.Normalize.symbols es) :=
      Nat.lt_of_lt_of_le (lt x) (Nat.pow_le_pow_right Nat.zero_lt_two (by unfold width; omega))
    intro g m
    rw [test_iff,read_complete (simple g m).1 fit,read_complete (simple g m).2 fit]
    exact selected.1 _ m

theorem build_iff [Subsingleton A] (cs : Words.CNF B)
    (gs : Guarded.GuardList A X B) (es : System A X) (simple : Simple gs) :
    Words.ThreeSAT.Sat (build cs gs es) ↔ ∃ σ v, Words.Guarded σ v cs gs es := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨_,_,build_sound simple h⟩
  · rintro ⟨σ,v,h⟩
    exact build_complete simple h

end JCA.Unary.Links
