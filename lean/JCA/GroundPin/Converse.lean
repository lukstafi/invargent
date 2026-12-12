import JCA.GroundPin.Cover

namespace JCA.GroundPin
open Pattern Partition LinearExamples
variable {S H : Type} {rank : S → Nat}

variable {R : Instance} (promise : R.Three)

include promise

theorem default_group (i : R.Item) : Nonempty R.Group := by
  have := promise.number
  have := i.isLt
  exact ⟨⟨0,by omega⟩⟩

theorem assigned {d : R.Item → Nat} {pick : R.Step → R.Token}
    (ok : ∀ s, d (pick s).row + mark R s = signal R (pick s)) :
    ∃ f : R.Item → R.Group, ∀ s, f (pick s).row = s.row := by
  classical
  let f (i : R.Item) : R.Group := if h : ∃ s, (pick s).row = i then h.choose.row
    else Classical.choice (default_group promise i)
  refine ⟨f,fun s => ?_⟩
  have h : ∃ a, (pick a).row = (pick s).row := ⟨s,rfl⟩
  rw [show f (pick s).row = h.choose.row from dif_pos h]
  have hit := ok h.choose
  rw [h.choose_spec] at hit
  exact pack R promise hit (ok s)

theorem reverse {d : R.Item → Nat} (hit : Cover R d) : R.Feasible := by
  obtain ⟨pick,ok⟩ := Classical.skolem.mp hit
  have inj (s t : R.Step) (eq : pick s = pick t) : s = t := by
    have h := ok s
    rw [eq] at h
    exact injective R (Nat.add_left_cancel (h.trans (ok t).symm))
  obtain ⟨f,g⟩ := assigned promise ok
  refine ⟨f,R.saturate f (fun j => ?_)⟩
  let xs := (names R.capacity).map (fun p => pick ⟨j,p⟩)
  have nd : xs.Nodup := by
    apply nd_map (names_nd _)
    intro x y h
    have same := inj ⟨j,x⟩ ⟨j,y⟩ h
    cases same
    rfl
  have le : xs.length ≤ (R.bucket f j).length := by
    apply length_le_cover nd
    intro t mt
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp mt
    exact (R.mem_bucket _ _ _).mpr (g ⟨j,p⟩)
  simpa only [xs,List.length_map,names_size,R.bucket_size] using le

/-- One ordinary implication, no prefix, a single complete ground
    example. A branching target admits exactly the same decoding. -/
theorem reduction (A : Alphabet rank) : question A R ↔ R.Triples := by
  rw [promise.iff_feasible]
  exact ⟨fun yes => (coverage A R yes).elim fun _ h => reverse promise h,forward A⟩

end JCA.GroundPin
