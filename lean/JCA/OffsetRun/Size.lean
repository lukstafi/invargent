import JCA.OffsetRun.Lengths

namespace JCA.OffsetRun
open Offsets Words.Normalize
open GroupRun (mass mass_append)
variable {S A : Type} {rank : S → Nat} {m n : Nat}

theorem written (p : Output rank) (alphabet : List S) :
    p.size alphabet = alphabet.length + 2*width p.n + 2 + mass p.premise +
      mass p.conclusion + mass p.exampleRow := by
  simp only [Output.size,Direct.size,Monadic.input,Monadic.count,Output.D,Output.C,
    List.length_cons,List.length_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    mass,show Colouring.written ([] : Row rank p.n) = 0 from rfl]
  omega

/-- Counts the finite variable ranges, both rows and all equation
    and pattern occurrences, apart from the supplied alphabet. -/
def space (n : Nat) := 2*width n + 2 + span n * (2*peak n + 12) + 10*n

theorem space_mono (h : n ≤ m) : space n ≤ space m := by
  have w : width n ≤ width m :=
    Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.mul_le_mul_left _ (span_mono h))
  unfold space
  repeat' first | exact h | exact w | exact span_mono h | exact peak_mono h |
    exact Nat.le_refl _ | apply Nat.add_le_add | apply Nat.mul_le_mul

variable (s : Words.Signature rank)

theorem build_size (ls : List (Words.Gate A (Fin m))) (alphabet : List S) :
    (convert (build s ls)).size alphabet ≤ alphabet.length + space (m+ls.length) := by
  have g := meet_mass (rank := rank) (m+ls.length)
  have p := pins_mass s (m+ls.length)
  have u := up_mass s (m+ls.length)
  have d := down_mass s (m+ls.length)
  have c := checks_mass s ls.get
  have a := sample_mass s ls.get
  have combine (v k : Nat) : v*3 + v*3 + v*(k+3) + v*(k+3) = v*(2*k+12) := by
    simp only [← Nat.mul_add]
    congr 1
    omega
  have := combine (span (m+ls.length)) (peak (m+ls.length))
  rw [written]
  simp only [build,convert,pre,post,mass_indexed,mass_append,space]
  omega

/-- Original coordinates plus one suffix slot and one test slot per
    normalized gate, with the spare slot of LowerRun.offset. -/
def extent (es : Words.System A (Fin m)) := m + 2*(symbols es + 3*es.length) + 1

theorem extent_eq (es : Words.System A (Fin m)) :
    (compile s es).n = extent es := by
  simp only [compile,convert,Offsets.compile,build,program,List.length_map,gate_count,extent]
  omega

def groups (l : Nat) := 6*l + 1

theorem extent_le (es : Words.System A (Fin m)) : extent es ≤ groups (Direct.cells es) := by
  unfold extent groups Direct.cells
  omega

theorem compile_size (es : Words.System A (Fin m)) (alphabet : List S) :
    (compile s es).size alphabet ≤ alphabet.length + space (extent es) := by
  rw [← extent_eq s es]
  exact build_size s _ _

open Polynomial in
def spaceGrowth : Growth space := by
  change Growth (fun n => space n)
  simp only [space,width,peak,mark,radix,span,count]
  repeat' first | exact linear | exact constant _ | apply plus | apply times

set_option maxRecDepth 4096 in
theorem space_degree (n : Nat) : space n ≤ space 1 * (n+1)^8 := spaceGrowth.le n

end JCA.OffsetRun
