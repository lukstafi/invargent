import JCA.LocalSlots.Codes
import JCA.LocalSlots.Finite

namespace JCA.LocalSlots.Ranked
open Programs Pattern Branching

variable {S X H : Type} {r : S → Nat} {k p d : Nat}

variable (P : Program r X)

/-- A non-erasing interpretation for unused symbols of the universal
    alphabet, with a height bound independent of the arities of T and E. -/
def fallback : (n : Nat) → P.Term (Fin n)
  | 0 => P.result
  | n+1 => node .arrow fun j =>
      if j.val = 0 then hole 0 else (fallback n).sub (fun i => hole i.succ)

theorem present (n : Nat) (i : Fin n) : occurs i (fallback P n) := by
  induction n with
  | zero => exact nomatch i
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact ⟨(0 : Fin 2),rfl⟩
    | succ j =>
      refine ⟨(1 : Fin 2),?_⟩
      change occurs j.succ ((fallback P n).sub (fun i => hole i.succ))
      exact (occurs_sub ..).mpr ⟨j,ih j,rfl⟩

theorem small (n : Nat) : Decision.height (fallback P n) ≤ n+1 := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [fallback,← Decision.height_iff]
    intro j
    rw [Decision.height_iff]
    dsimp only
    split
    · exact Nat.succ_pos _
    · rw [Restricted.Wide.rename_height]; exact ih

namespace Key
variable (A : Key r k p)

open Classical in
noncomputable def restore (c : Code k p) : P.Term (Fin (rank k p c)) :=
  if h : ∃ s, A.label s = c then
    node (.original h.choose) (fun j => hole (Fin.cast (congrArg (rank k p) h.choose_spec) j))
  else fallback P _

theorem recover (s : S) : A.restore P (A.label s) = node (rank := P.rank) (.original s) hole := by
  have h : ∃ t, A.label t = A.label s := ⟨s,rfl⟩
  rw [restore,dif_pos h]
  have aux (t) (e : A.label t = A.label s) :
      (node (rank := P.rank) (.original t)
        (fun j => hole (Fin.cast (congrArg (rank k p) e) j))) =
      node (rank := P.rank) (.original s) hole := by
    have he := A.inj _ _ (congrArg Prod.fst e)
    subst t
    rfl
  exact aux _ h.choose_spec

theorem includes (c : Code k p) (j : Fin (rank k p c)) : occurs j (A.restore P c) := by
  rw [restore]
  split
  · rename_i h
    have e := congrArg (rank k p) h.choose_spec
    refine ⟨Fin.cast e.symm j,?_⟩
    exact Fin.ext rfl
  · exact present ..

theorem short (c : Code k p) : Decision.height (A.restore P c) ≤ p + 2 := by
  rw [restore]
  split
  · rw [← Decision.height_iff]
    intro j
    trivial
  · exact Nat.le_trans (Ranked.small ..) (Nat.succ_le_succ (Nat.le_of_lt c.2.isLt))

noncomputable def down : Frames (A.rename P).rank P.rank where
  frame
    | .original c => A.restore P c
    | .tag => node .tag hole
    | .field i => node (.field i) hole
    | .result => node .result hole
    | .arrow => node .arrow hole

theorem keeps_down : (A.down P).Keeps := by
  intro s i
  cases s with
  | original c => exact A.includes P c i
  | tag | result | field | arrow => exact ⟨i,rfl⟩

theorem downward (q : Pattern r H) :
    (A.down P).term ((A.rename P).extend.term (A.encode.term q)) = P.extend.term q := by
  induction q with
  | hole => rfl
  | node s f ih =>
    simp only [down,Program.extend,Frames.term,sub,encode,recover] at *
    exact congrArg _ (funext ih)

theorem drop_accept {q : X → (A.rename P).Term H} (ok : Restricted.Accept (A.rename P) q) :
    Restricted.Accept P (fun x => (A.down P).term (q x)) := by
  intro i
  have h := carry _ _ (A.keeps_down P) ok i
  simp only [Restricted.intro,Restricted.use] at h
  change Form _ (fun x => (A.down P).term ((A.rename P).extend.term (A.encode.term (P.K i x))))
    (fun y => (A.down P).term ((A.rename P).extend.term (A.encode.term (P.U i y)))) at h
  simp only [downward] at h
  exact h

end Key
end JCA.LocalSlots.Ranked
