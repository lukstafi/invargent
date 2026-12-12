import JCA.GroundPin.Forward

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

open Port
variable (A : Alphabet rank) (R : Instance)

/-- A cover translates one consecutive run of signals per item. -/
def Cover (d : R.Item → Nat) :=
  ∀ s : R.Step, ∃ t : R.Token, d t.row + mark R s = signal R t

theorem must_read {P : Port R → Pattern rank H} {hi : H → Tree rank}
    (ok : Ordinary (D A R) (C A R) (inst P)) (ex : ∀ u, high A R u = (P u).eval hi)
    {s : R.Step} {x : H} (pin : P (marker s) = hole x) : ∃ t, occurs x (P (unit t)) := by
  classical
  have value : hi x = A.spine (mark R s) := by
    have := ex (marker s)
    rw [pin,eval] at this
    exact this.symm
  have ne : hi x ≠ A.base := value ▸ A.positive (Nat.succ_pos _)
  have free (u) (fixed : high A R u = A.base) : ¬ occurs x (P u) :=
    fun hit => ne (A.at_base hit ((ex u).symm.trans fixed))
  apply Classical.byContradiction
  intro miss
  obtain ⟨v,⟨lo,hv⟩,d⟩ := (ok ()).1
  let ρ (y) := if y = x then hi x else lo y
  let w := fun u => (P u).eval ρ
  have stable (u) (no : ¬ occurs x (P u)) : w u = v u := by
    rw [hv]
    exact congr_eval _ fun y hit => if_neg (show y ≠ x from fun e => no (e ▸ hit))
  obtain ⟨anchors,units⟩ := (premise A R _).mp d
  have holds : Holds (D A R) w := by
    apply (premise A R w).mpr
    exact ⟨fun u => (stable _ (free _ rfl)).trans (anchors u),fun t =>
      (stable _ (fun h => miss ⟨t,h⟩)).trans ((units t).trans (stable _ (free _ rfl)).symm)⟩
  have bad := (conclusion A R _).mp ((ok ()).2 w ⟨ρ,fun _ => rfl⟩ holds) s
  exact ne (by simpa only [w,pin,eval,ρ,if_pos rfl] using bad)

theorem coverage (yes : question A R) : ∃ d, Cover R d := by
  obtain ⟨H,P,ok,hi,ex⟩ := (patterns A R).mp yes
  obtain ⟨v,⟨lo,hv⟩,d⟩ := (ok ()).1
  have out := (conclusion A R _).mp ((ok ()).2 v ⟨lo,hv⟩ d)
  refine ⟨fun i => A.length (v (start i)),fun s => ?_⟩
  have low := (hv (marker s)).symm.trans (out s)
  have top : (P (marker s)).eval hi = A.spine (mark R s) := (ex _).symm
  obtain ⟨x,pin⟩ := A.bare (Nat.succ_pos _) low top
  obtain ⟨t,hit⟩ := must_read A R ok ex pin
  rw [pin,eval] at low top
  refine ⟨t,?_⟩
  change A.length (v (start t.row)) + _ = _
  rw [← ((premise A R _).mp d).2 t,hv]
  exact A.shift (Nat.succ_pos _) low top hit (ex _).symm

end JCA.GroundPin
