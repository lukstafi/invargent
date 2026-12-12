import JCA.Unary.LinkCircuit
import JCA.Unary.GuardWitness
import JCA.Unary.CheckCNF

namespace JCA.Unary.Links
variable {A X B U : Type} [Subsingleton A] [DecidableEq X] [DecidableEq B]
attribute [local instance] Guarded.letters Guarded.hashed
variable (a : U) (cs : Words.CNF B) (gs : Guarded.GuardList A X B) (es : System A X)

/-- A specialized compiler for links between unknowns or the empty word.
    The semantic theorems require the simple-side invariant. -/
def compile : Words.ThreeSAT.Formula Nat := CNF.numbered (build cs gs es)

def compileFast : Words.ThreeSAT.Formula Nat := CNF.fastNumbered (build cs gs es)

@[csimp] theorem compile_eq : @compile = @compileFast := by
  funext A X B _ _ _ cs gs es
  exact (CNF.fast_eq (build cs gs es)).symm

theorem compile_iff (simple : Simple gs) : Words.ThreeSAT.Sat (compile cs gs es) ↔
    ∃ σ v, Words.Guarded σ v cs gs es :=
  (CNF.numbered_iff _).trans (build_iff cs gs es simple)

theorem compile_size : (compile cs gs es).length = cost cs gs es := by
  rw [compile,CNF.numbered,List.length_map,build_size]

theorem compile_bound : CNF.Within (3 * cost cs gs es) (compile cs gs es) := by
  rw [← build_size]
  exact CNF.numbered_bound _

theorem check_iff (simple : Simple gs) : (∃ σ v, Words.Guarded σ v cs gs es) ↔
    ∃ bs, bs.length = 3 * cost cs gs es ∧ CNF.check (compile cs gs es) bs := by
  rw [← compile_iff cs gs es simple,← compile_size]
  exact CNF.exact (cs := compile cs gs es) (by rw [compile_size]; exact compile_bound cs gs es)

/-- Recover words and Boolean selectors from any numeric assignment. -/
def extract (v : Nat → Bool) : (X → List A) × (B → Bool) :=
  let u := CNF.restore (build cs gs es) v
  (solution gs es u,Guarded.flags u)

theorem extract_solves (simple : Simple gs) {v : Nat → Bool} (h : CNF.Models v (compile cs gs es)) :
    Words.Guarded (extract cs gs es v).1 (extract cs gs es v).2 cs gs es :=
  build_sound simple (CNF.restore_model h)

def reduce : System U (Words.ThreeSAT.Var Nat) := Words.ThreeSAT.encode a (compile cs gs es)

theorem reduce_iff (simple : Simple gs) : Words.Solvable (reduce a cs gs es) ↔
    ∃ σ v, Words.Guarded σ v cs gs es :=
  (Words.ThreeSAT.word_reduction a _).trans (compile_iff cs gs es simple)

theorem reduce_size :
    (reduce a cs gs es).length = 4 * cost cs gs es ∧
      Words.Normalize.symbols (reduce a cs gs es) = 14 * cost cs gs es := by
  rw [reduce,Words.Normalize.length_total]
  obtain ⟨m,l,v⟩ := Words.ThreeSAT.input_counts a (compile cs gs es)
  rw [m,l,v,compile_size]
  omega

theorem numbered_iff (simple : Simple gs) : Words.Solvable (Words.number (reduce a cs gs es)) ↔
    ∃ σ v, Words.Guarded σ v cs gs es :=
  (Words.number_iff _).trans (reduce_iff a cs gs es simple)

theorem numbered_size :
    (Words.pool (reduce a cs gs es)).length = 10 * cost cs gs es ∧
    (Words.number (reduce a cs gs es)).length = 4 * cost cs gs es ∧
    Words.Normalize.symbols (Words.number (reduce a cs gs es)) = 14 * cost cs gs es := by
  obtain ⟨m,n⟩ := Words.number_count (reduce a cs gs es)
  rw [m,n]
  exact ⟨(Guarded.pool_size _ _).trans (congrArg (10 * ·) (compile_size cs gs es)),reduce_size ..⟩

theorem tiny_iff (simple : Simple gs) :
    (∃ τ, Words.Satisfies τ (Words.number (reduce a cs gs es)) ∧
      ∀ i, (τ i).length ≤ 2) ↔ ∃ σ v, Words.Guarded σ v cs gs es := by
  constructor
  · rintro ⟨τ,h,_⟩
    exact (numbered_iff a cs gs es simple).mp ⟨τ,h⟩
  · intro yes
    obtain ⟨v,h⟩ := (compile_iff cs gs es simple).mpr yes
    let xs := Words.pool (reduce a cs gs es)
    refine ⟨fun i => Words.ThreeSAT.valuation a v xs[i],?_,fun _ => Guarded.tiny a v _⟩
    intro e m
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    have ok := Words.ThreeSAT.forward a v h p hp
    obtain ⟨left,right⟩ := Words.Number.covers hp
    exact (Words.Number.write _ _ left).1.trans (ok.trans (Words.Number.write _ _ right).1.symm)

theorem check_sound (simple : Simple gs) {bs : List Bool} (h : CNF.check (compile cs gs es) bs) :
    let output := extract cs gs es (CNF.lookup bs)
    Words.Guarded output.1 output.2 cs gs es :=
  extract_solves cs gs es simple ((CNF.check_iff _ _).mp h).2

def readWords (τ : Fin (Words.pool (reduce a cs gs es)).length → List U) :=
  extract cs gs es (Words.ThreeSAT.assignment (Words.Number.names _ τ))

theorem readWords_ok (simple : Simple gs) {τ}
    (h : Words.Satisfies τ (Words.number (reduce a cs gs es))) :
    Words.Guarded (readWords a cs gs es τ).1 (readWords a cs gs es τ).2 cs gs es := by
  have restored : Words.Satisfies (Words.Number.names _ τ) (reduce a cs gs es) := by
    intro e m
    rw [← Words.Number.read,← Words.Number.read]
    exact h _ (List.mem_map_of_mem m)
  exact extract_solves cs gs es simple (Words.ThreeSAT.backward restored)

end JCA.Unary.Links
