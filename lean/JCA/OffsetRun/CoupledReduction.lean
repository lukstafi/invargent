import JCA.OffsetRun.CoupledGates
import JCA.OffsetRun.Output

namespace JCA.OffsetRun.Coupled
open Offsets Words
variable {S A : Type} {rank : S → Nat} {m : Nat} (s : Signature rank)

def build (gs : List (Gate A (Fin m))) : Problem rank :=
  ⟨m+gs.length,preBy s (plan.key (m+gs.length)).value (glue gs.get rank ++ sample s gs.get),
    post s (checks s gs.get)⟩

theorem gates [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (gs : List (Gate A (Fin m))) : (build s gs).Yes ↔ Gate.Feasible gs := by
  constructor
  · intro ok
    obtain ⟨l,h⟩ := backward s gs.get mono _ (fun i j => (bound i j).1)
      (fits (Short.valid _).2.2 (Short.valid _).1) ok
    refine ⟨fun x => List.replicate (l x) a,fun g mem => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    rw [length_iff]
    simpa only [List.length_replicate] using h i
  · rintro ⟨σ,h⟩
    exact forward s gs.get _ (fun x => (σ x).length)
      fun j => (length_iff ..).mp (h _ (List.get_mem ..))

def compile (es : System A (Fin m)) :=
  convert (build s (program m (Normalize.emit 0 es)))

theorem reduction [Subsingleton A] (a : A) (mono : Monadic.Mono rank)
    (es : System A (Fin m)) : (compile s es).Yes ↔ Solvable es :=
  (convert_iff s.base (build s _) rfl).trans ((gates s a mono _).trans
    ((LowerRun.feasible_iff (LowerRun.offset_ok es)).trans (Normalize.normalize es)))

end JCA.OffsetRun.Coupled
