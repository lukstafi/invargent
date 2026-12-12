import JCA.OffsetRun.CurvePad
import JCA.OffsetRun.Output

namespace JCA.OffsetRun.Curve
open Offsets Wire Words
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

def build (gs : List (Gate A (Fin m))) :=
  buildBy s (pad gs) (plan.key (m+1+(pad gs).length)).value

theorem backward (mono : Monadic.Mono rank) (gs : List (Gate A (Fin m)))
    (ok : (build s gs).Yes) :
    ∃ l, ∀ j, arithmetic l ((pad gs).get j) := by
  let n := m+1+(pad gs).length
  let p := Short.modulus n
  have pos : ∀ i j, 0 < grid (n := n) p i j := fun _ _ => Nat.succ_pos _
  obtain ⟨B,E,answer⟩ := ok
  obtain ⟨a,sat,d⟩ := (answer false).1
  obtain ⟨b,lo,hi,all⟩ := coverage s pos mono (low := checks s (pad gs).get)
    (sample := sample s (pad gs).get) answer sat d
  refine ⟨_,arithmetic_of s _ lo hi (fun i => ?_)⟩
  have hit := transfer (size gs) (Short.valid n).2.2 (Short.valid n).1 i
    (change s.base (b (h i))) (fun x => change (a (z x)) (b (z x)))
    (fun x => change (a (z x)) (b (y x))) (folded gs s lo hi) (all i)
  simp only [change,base_size] at hit
  omega

theorem gates [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (gs : List (Gate A (Fin m))) : (build s gs).Yes ↔ Gate.Feasible gs := by
  rw [← feasible gs]
  constructor
  · intro ok
    obtain ⟨l,h⟩ := backward s mono gs ok
    refine ⟨fun x => List.replicate (l x) a,fun g mem => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    rw [length_iff]
    simpa only [List.length_replicate] using h i
  · rintro ⟨σ,h⟩
    exact forwardBy s (pad gs).get _ (fun x => (σ x).length)
      fun j => (length_iff ..).mp (h _ (List.get_mem ..))

def compile (es : System A (Fin m)) :=
  convert (build s (program m (Normalize.emit 0 es)))

theorem reduction [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (es : System A (Fin m)) : (compile s es).Yes ↔ Solvable es :=
  (convert_iff s.base (build s _) rfl).trans ((gates s a mono _).trans
    ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans (Normalize.normalize es)))

end JCA.OffsetRun.Curve
