import JCA.BitRun.Verifier
import JCA.Unary.LinkExamples

namespace JCA.BitRun
open Unary Unary.CNF Words.ThreeSAT

/-- A fixture can assign a bit to each occurrence using a named valuation.
    The metered verifier reads only the first occurrence of each name. -/
theorem replay_named {V : Type} [DecidableEq V] (cs : Formula V) (v : V → Bool) :
    (Check.verify (numbered cs) ((names cs).map v)).result = accepts v cs := by
  have eq : CNF.lookup ((names cs).map v) = numberModel cs v := by
    funext i
    simp [CNF.lookup,numberModel]
  rw [(Check.verify ..).correct]
  apply Bool.eq_iff_iff.mpr
  rw [CNF.check_iff,accepts_iff,eq,List.length_map,name_count]
  constructor
  · rintro ⟨_,ok⟩ c m
    obtain ⟨a,b,d⟩ := present m
    simpa only [restore,numberModel,SatAt,TrueAt,get_index a,get_index b,get_index d,
      Option.map_some,Option.getD_some] using restore_model ok c m
  · exact fun h => ⟨by simp [numbered],number_model h⟩

namespace Copy
open Unary.Examples

/-- Fix x to one letter. The flag copies x to y when true and erases x
    when false. For the test table, set both lengths to one. -/
def sample (b : Bool) := Links.build (choose b) copies fixedRow
def bits (b : Bool) := (names (sample b)).map (Guarded.extend (fun _ => b) (fun _ => 1))
def emit (b : Bool) := compile (choose b) copies fixedRow
def verify (b : Bool) := Check.verify (emit b).result (bits b)

theorem accepts_copy : (verify true).result := by
  unfold verify
  rw [(emit true).correct]
  exact (replay_named (sample true) _).trans canCopy

theorem rejects_erase : ¬Words.ThreeSAT.Sat (emit false).result := by
  rw [(emit false).correct]
  exact eraseImpossible

theorem erase_test : (verify false).result = false := by
  unfold verify
  rw [(emit false).correct]
  exact (replay_named (sample false) _).trans cannotErase

def counts (b : Bool) :=
  let r := emit b
  let t := bits b
  let v := Check.verify r.result t
  (r.result.length,r.ticks,t.length,v.result,v.ticks)

end Copy
end JCA.BitRun
