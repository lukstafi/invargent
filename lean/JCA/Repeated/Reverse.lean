import JCA.Repeated.Counter
import JCA.Repeated.Forward

namespace JCA.Repeated.Rules
open Binary BinaryJCA.OneConstant

variable {G H : Type} {L : Layout (G ⊕ Unit)} {k : Nat} (R : Rules L k)

theorem calls_opaque (raw : Raw) (j : Port k) :
    state L.bound (R.lcall raw j) = .opaque ∧ state L.bound (R.rcall j) = .opaque := by
  have cut_ok (i : Fin k) (q : Ground L) : state L.bound (cut L (mode i) q) = .opaque := by
    rw [cut_root L (R.lt_mode i)]
    exact macro_opaque _ _ _ (Nat.lt_of_lt_of_le (R.lt_mode i) L.room)
  unfold lcall rcall
  cases Column.ofIndex j with
  | enter i => exact ⟨cut_ok i _,rfl⟩
  | leave i => exact ⟨rfl,cut_ok i _⟩
  | tail =>
    refine ⟨?_,rfl⟩
    rw [leftAt,cell,suffix_root L L.positive]
    exact macro_opaque _ _ _ (Nat.lt_of_lt_of_le L.positive L.room)

theorem cut_at (goal p : Ground L) (i : Fin k) (j : Nat) :
    decode L (R.counter goal) (cut L (mode i) p) j =
      if mode i = j then (p,0) else (R.fallback j,0) := by
  split
  · rename_i eq; subst j
    rw [decode_cut L _ (Nat.le_of_lt (R.lt_mode i)),R.closed]
  · rename_i ne
    rw [cut_root L (R.lt_mode i),wrong_mode L _ (R.lt_mode i) _ _ ne]
    rfl

theorem tail_at (d : H → Raw) (t : Source L H) (j : Nat) :
    decode L (R.counter (fill (R.data d) t)) (cell L () (encode L d t) .a) j =
      (R.fallback j,0) := by
  by_cases zero : 0 = j
  · subst j
    let goal := fill (R.data d) t
    let M := R.counter goal
    rw [decode_cell L _ R.binary,decode_atom]
    change (_, 0 + R.bad goal (decode L M (encode L d t) 0).1) = (_,0)
    rw [show (decode L M (encode L d t) 0).1 = goal from R.head _ d t]
    simp only [bad, if_pos (Reach.refl _)]
    rfl
  · rw [cell,suffix_root L L.positive,wrong_mode L _ L.positive _ _ zero]
    rfl

/-- Only the entering port can make a genuine directed step. In its
    own mode it pairs a rule's left side with its right side. -/
theorem related (d : H → Raw) (t : Source L H) (c : Port k) (j : Nat) :
    let M := R.counter (fill (R.data d) t)
    R.Related (decode L M (R.lcall (encode L d t) c) j) (decode L M (R.rcall c) j) := by
  dsimp only [lcall,rcall]
  cases Column.ofIndex c with
  | enter i =>
    rw [leftAt,rightAt,decode_atom,cut_at]
    change R.Related _ (R.fallback j,0)
    split
    · rename_i eq; subst j; rw [fallback_mode]
      exact ⟨.rule i,Nat.le_refl _⟩
    · exact ⟨.refl _,Nat.le_refl _⟩
  | leave i =>
    rw [leftAt,rightAt,decode_atom,cut_at]
    change R.Related (R.fallback j,0) _
    split
    · rename_i eq; subst j; rw [fallback_mode]
      exact ⟨.refl _,Nat.le_refl _⟩
    · exact ⟨.refl _,Nat.le_refl _⟩
  | tail =>
    rw [leftAt,rightAt,decode_atom,R.tail_at]
    exact ⟨.refl _,Nat.le_refl _⟩

/-- The head on the left adds one to the count exactly if the decoded
    start cannot reach the goal. The right side already supplies the
    entire tail, so monotonicity excludes this increment. -/
theorem recover {s t : Source L H} {d : H → Raw}
    (ok : R.ListProof (encode L d s) (encode L d t)) :
    R.Reach (fill (R.data d) s) (fill (R.data d) t) := by
  obtain ⟨body,_,shift⟩ := ok
  let goal := fill (R.data d) t
  let M := R.counter goal
  have rel := (R.monotone goal).context L (R.lcall (encode L d t)) R.rcall
    (fun j => (R.calls_opaque (encode L d t) j).1) (fun j => (R.calls_opaque (encode L d t) j).2) (R.related d t) body 0
  rw [shift,decode_cell L _ R.binary] at rel
  let n := (decode L M (body.sub R.rcall) 0).2
  have noRoom : n + R.bad goal (decode L M (encode L d s) 0).1 ≤ n := rel.2
  rw [show (decode L M (encode L d s) 0).1 = fill (R.data d) s from R.head _ d s] at noRoom
  unfold bad at noRoom
  split at noRoom
  · assumption
  · omega

theorem encoded_iff (s t : Source L H) : R.Encoded s t ↔ R.Possible s t := by
  constructor
  · rintro ⟨d,_,proof⟩
    exact ⟨_,R.recover proof⟩
  · exact forward

end JCA.Repeated.Rules
